"""Read Bazel's unpacked or cached ZIP undeclared receipt without extraction."""
import argparse
import hashlib
import json
import tarfile
from pathlib import Path, PurePosixPath
import zipfile

MAX_BYTES = 1024 * 1024
PROGRAMS = {"p4rt", "p4rt_program_table", "p4rt_read",
            "p4rt_route_measurement_test", "p4rt_set_forwarding_pipeline", "p4rt_write"}


def collect(test_directory):
    directory = Path(test_directory) / "test.outputs"
    plain = directory / "installed-packages.json"
    archive = directory / "outputs.zip"
    candidates = []
    if plain.is_file():
        if plain.stat().st_size > MAX_BYTES:
            raise ValueError("oversized installed receipt")
        candidates.append(plain.read_bytes())
    if archive.is_file():
        with zipfile.ZipFile(archive) as zipped:
            receipts = []
            for entry in zipped.infolist():
                path = PurePosixPath(entry.filename)
                if path.is_absolute() or ".." in path.parts or "\\" in entry.filename:
                    raise ValueError("unsafe undeclared-output ZIP member")
                if path.name == "installed-packages.json":
                    receipts.append(entry)
            if len(receipts) != 1 or receipts[0].filename != "installed-packages.json":
                raise ValueError("missing or ambiguous ZIP installed receipt")
            entry = receipts[0]
            if entry.file_size > MAX_BYTES:
                raise ValueError("oversized ZIP installed receipt")
            candidates.append(zipped.read(entry))
    if not candidates:
        raise ValueError("missing installed receipt in unpacked/ZIP test outputs")
    if any(data != candidates[0] for data in candidates):
        raise ValueError("conflicting unpacked/ZIP installed receipts")
    report = json.loads(candidates[0])
    if report.get("status") != "passed" or report.get("module") != "sonic-pins":
        raise ValueError("invalid installed receipt status/module")
    if set(report.get("programs", {})) != PROGRAMS:
        raise ValueError("incomplete installed program receipt")
    for result in report["programs"].values():
        if (not result.get("build_id") or not result.get("runtime_sha256")
                or not result.get("debug_sha256")
                or result.get("without_symbols", {}).get("found") is not False
                or result.get("with_symbols", {}).get("found") is not True):
            raise ValueError("invalid installed debug-contract receipt")
    return candidates[0]


def verify_payload(data, runtime, debug, metadata):
    report = json.loads(data)
    with Path(runtime).open("rb") as stream:
        payload_hash = hashlib.file_digest(stream, "sha256").hexdigest()
    meta = json.loads(Path(metadata).read_text())
    if meta.get("packages", {}).get("sonic-p4rt", {}).get("payload_sha256") != payload_hash:
        raise ValueError("staged metadata does not bind staged runtime TAR")
    for archive, kind in [(runtime, "runtime"), (debug, "debug")]:
        hashes = {}
        with tarfile.open(archive) as source:
            for member in source:
                if not member.isfile():
                    continue
                name = member.name.removeprefix("./")
                if kind == "runtime":
                    key = name.removeprefix("usr/local/bin/")
                    if name != "usr/local/bin/" + key or key not in PROGRAMS:
                        raise ValueError("unexpected staged runtime payload")
                else:
                    matches = [key for key, result in report["programs"].items()
                               if name == "usr/lib/debug/.build-id/" + result["build_id"][:2]
                               + "/" + result["build_id"][2:] + ".debug"]
                    if len(matches) != 1:
                        raise ValueError("staged debug build ID differs from tested receipt")
                    key = matches[0]
                if key in hashes:
                    raise ValueError("duplicate staged payload")
                with source.extractfile(member) as stream:
                    hashes[key] = hashlib.file_digest(stream, "sha256").hexdigest()
        if set(hashes) != PROGRAMS:
            raise ValueError("incomplete staged payload")
        if any(hashes[key] != result[kind + "_sha256"]
               for key, result in report["programs"].items()):
            raise ValueError("staged " + kind + " bytes differ from tested receipt")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test-directory", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--runtime", required=True, type=Path)
    parser.add_argument("--debug", required=True, type=Path)
    parser.add_argument("--metadata", required=True, type=Path)
    args = parser.parse_args()
    data = collect(args.test_directory)
    verify_payload(data, args.runtime, args.debug, args.metadata)
    # Exclusive output avoids silently replacing an earlier receipt.
    with args.output.open("xb") as output:
        output.write(data)


if __name__ == "__main__":
    main()
