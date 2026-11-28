"""Read Bazel's unpacked or cached ZIP undeclared receipt without extraction."""
import argparse
import json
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test-directory", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    data = collect(args.test_directory)
    # Exclusive output avoids silently replacing an earlier receipt.
    with args.output.open("xb") as output:
        output.write(data)


if __name__ == "__main__":
    main()
