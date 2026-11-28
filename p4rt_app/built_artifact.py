"""Select the actual successful build output from Bazel BEP, not a new query."""
import argparse
import json
from pathlib import Path
from urllib.parse import unquote, urlparse


def built_file(events, label):
    sets = {}
    targets = []
    for event in events:
        identity = event.get("id", {})
        if "namedSet" in identity:
            sets[identity["namedSet"]["id"]] = event["namedSetOfFiles"]
        if identity.get("targetCompleted", {}).get("label") == label:
            targets.append(event["completed"])
    if len(targets) != 1 or targets[0].get("success") is not True:
        raise ValueError("no unique successful built target: " + label)
    files = []
    def visit(identifier, active):
        if identifier in active or identifier not in sets:
            raise ValueError("missing/cyclic build output set")
        node = sets[identifier]
        files.extend(node.get("files", []))
        for child in node.get("fileSets", []):
            visit(child["id"], active | {identifier})
    for group in targets[0].get("outputGroup", []):
        if group.get("name") == "default":
            for node in group.get("fileSets", []):
                visit(node["id"], set())
    uris = {item.get("uri", "") for item in files}
    if len(uris) != 1:
        raise ValueError("built target must have one default artifact")
    uri = urlparse(uris.pop())
    if uri.scheme != "file" or uri.netloc:
        raise ValueError("built artifact is not a local file")
    path = Path(unquote(uri.path))
    if not path.is_absolute() or not path.is_file():
        raise ValueError("actual built artifact is missing: " + str(path))
    return path


def test_directory(events, label):
    results = [event["testResult"] for event in events
               if event.get("id", {}).get("testResult", {}).get("label") == label]
    if len(results) != 1 or results[0].get("status") != "PASSED":
        raise ValueError("no unique passed test result: " + label)
    output_names = {
        "test.outputs__outputs.zip": "outputs.zip",
        "test.outputs/installed-packages.json": "installed-packages.json",
    }
    outputs = [item for item in results[0].get("testActionOutput", [])
               if item.get("name") in output_names]
    if len(outputs) != 1:
        raise ValueError("no unique declared installed receipt output in test event")
    uri = urlparse(outputs[0].get("uri", ""))
    if uri.scheme != "file" or uri.netloc:
        raise ValueError("test output is not a local file")
    archive = Path(unquote(uri.path))
    if (not archive.is_absolute() or not archive.is_file()
            or archive.name != output_names[outputs[0]["name"]]
            or archive.parent.name != "test.outputs"):
        raise ValueError("declared test receipt output is missing or unexpected")
    return archive.parent.parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bep", required=True, type=Path)
    parser.add_argument("--label", required=True)
    parser.add_argument("--test-output", action="store_true")
    args = parser.parse_args()
    events = [json.loads(line) for line in args.bep.read_text().splitlines()]
    print(test_directory(events, args.label) if args.test_output else built_file(events, args.label))


if __name__ == "__main__":
    main()
