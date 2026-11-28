import json
from pathlib import Path
import tempfile
import unittest
import zipfile
from collect_installed_receipt import collect, PROGRAMS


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

    def test_configured_directory_not_ambient(self):
        self.zipped([("installed-packages.json", self.data)])
        other = self.root / "different-configuration"
        with self.assertRaises(ValueError):
            collect(other)


if __name__ == "__main__":
    unittest.main()
