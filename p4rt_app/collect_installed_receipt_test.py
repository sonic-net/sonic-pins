import hashlib
import io
import json
import tarfile
from pathlib import Path
import tempfile
import unittest
import zipfile
from collect_installed_receipt import collect, PROGRAMS, verify_payload


class ReceiptTest(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.outputs = self.root / "test.outputs"
        self.outputs.mkdir()
        result = {"build_id": "abc", "runtime_sha256": "a" * 64,
                  "debug_sha256": "b" * 64, "without_symbols": {"found": False},
                  "with_symbols": {"found": True}}
        self.data = json.dumps({"status": "passed", "module": "sonic-pins",
                                "programs": {name: result for name in PROGRAMS}}).encode()

    def zipped(self, entries):
        with zipfile.ZipFile(self.outputs / "outputs.zip", "w") as zipped:
            for name, data in entries:
                zipped.writestr(name, data)

    def test_unpacked(self):
        (self.outputs / "installed-packages.json").write_bytes(self.data)
        self.assertEqual(collect(self.root), self.data)

    def test_cached_zip(self):
        self.zipped([("installed-packages.json", self.data)])
        self.assertEqual(collect(self.root), self.data)

    def test_matching_both(self):
        self.zipped([("installed-packages.json", self.data)])
        (self.outputs / "installed-packages.json").write_bytes(self.data)
        self.assertEqual(collect(self.root), self.data)

    def test_missing(self):
        with self.assertRaises(ValueError):
            collect(self.root)

    def test_malformed(self):
        self.zipped([("installed-packages.json", b"not JSON")])
        with self.assertRaises(ValueError):
            collect(self.root)

    def test_traversal(self):
        self.zipped([("../installed-packages.json", self.data)])
        with self.assertRaises(ValueError):
            collect(self.root)
        self.assertFalse((self.root / "installed-packages.json").exists())

    def test_multiple(self):
        self.zipped([("installed-packages.json", self.data),
                     ("other/installed-packages.json", self.data)])
        with self.assertRaises(ValueError):
            collect(self.root)

    def payload_fixture(self):
        programs = {}
        runtime, debug, metadata = [self.root / name for name in ["runtime.tar", "debug.tar", "metadata.json"]]
        with tarfile.open(runtime, "w") as rt, tarfile.open(debug, "w") as dbg:
            for index, name in enumerate(sorted(PROGRAMS)):
                ident = f"{index + 1:040x}"
                result = {"build_id": ident}
                for archive, kind, path in [(rt, "runtime", "usr/local/bin/" + name),
                                             (dbg, "debug", "usr/lib/debug/.build-id/" + ident[:2] + "/" + ident[2:] + ".debug")]:
                    data = (kind + name).encode()
                    entry = tarfile.TarInfo(path)
                    entry.size = len(data)
                    archive.addfile(entry, io.BytesIO(data))
                    result[kind + "_sha256"] = hashlib.sha256(data).hexdigest()
                programs[name] = result
        metadata.write_text(json.dumps({"packages": {"sonic-p4rt": {
            "payload_sha256": hashlib.sha256(runtime.read_bytes()).hexdigest()}}}))
        return json.dumps({"programs": programs}).encode(), runtime, debug, metadata

    def test_exact_staged_payload_binding(self):
        verify_payload(*self.payload_fixture())

    def test_different_tested_binary_rejected(self):
        data, runtime, debug, metadata = self.payload_fixture()
        report = json.loads(data)
        report["programs"]["p4rt"]["runtime_sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            verify_payload(json.dumps(report).encode(), runtime, debug, metadata)

    def test_different_debug_build_id_rejected(self):
        data, runtime, debug, metadata = self.payload_fixture()
        report = json.loads(data)
        report["programs"]["p4rt"]["build_id"] = "f" * 40
        with self.assertRaises(ValueError):
            verify_payload(json.dumps(report).encode(), runtime, debug, metadata)

    def test_metadata_payload_hash_rejected(self):
        data, runtime, debug, metadata = self.payload_fixture()
        metadata.write_text('{"packages": {}}')
        with self.assertRaises(ValueError):
            verify_payload(data, runtime, debug, metadata)

    def test_configured_directory_not_ambient(self):
        self.zipped([("installed-packages.json", self.data)])
        other = self.root / "different-configuration"
        with self.assertRaises(ValueError):
            collect(other)


if __name__ == "__main__":
    unittest.main()
