from pathlib import Path
import tempfile
import unittest
from built_artifact import built_file


class BuiltArtifactTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.path = Path(self.temp.name) / "actual-ST-config.json"
        self.path.write_text("{}")
        self.events = [
            {"id": {"namedSet": {"id": "1"}}, "namedSetOfFiles":
             {"files": [{"uri": self.path.as_uri()}]}},
            {"id": {"targetCompleted": {"label": "//p4rt_app:runtime_packages.json"}},
             "completed": {"success": True, "outputGroup":
                           [{"name": "default", "fileSets": [{"id": "1"}]}]}},
        ]

    def test_actual_configured_file(self):
        self.assertEqual(built_file(self.events, "//p4rt_app:runtime_packages.json"), self.path)

    def test_snapshot_survives_output_removal(self):
        import shutil
        selected = built_file(self.events, "//p4rt_app:runtime_packages.json")
        snapshot = Path(self.temp.name) / "staged-metadata.json"
        shutil.copyfile(selected, snapshot)
        selected.unlink()
        self.assertEqual(snapshot.read_text(), "{}")
        with self.assertRaises(ValueError):
            built_file(self.events, "//p4rt_app:runtime_packages.json")

    def test_missing_target(self):
        with self.assertRaises(ValueError):
            built_file(self.events, "//different:configuration")

    def test_failed_target(self):
        self.events[-1]["completed"]["success"] = False
        with self.assertRaises(ValueError):
            built_file(self.events, "//p4rt_app:runtime_packages.json")

    def test_missing_actual_file(self):
        self.path.unlink()
        with self.assertRaises(ValueError):
            built_file(self.events, "//p4rt_app:runtime_packages.json")

    def test_ambiguous(self):
        self.events.append(self.events[-1])
        with self.assertRaises(ValueError):
            built_file(self.events, "//p4rt_app:runtime_packages.json")


if __name__ == "__main__":
    unittest.main()
