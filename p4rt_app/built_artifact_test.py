from pathlib import Path
import tempfile
import unittest
from built_artifact import built_file, test_directory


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

    def output_events(self):
        directory = Path(self.temp.name) / "test-target" / "test.outputs"
        directory.mkdir(parents=True)
        archive = directory / "outputs.zip"
        archive.write_bytes(b"fixture")
        events = [{"id": {"testResult": {"label": "//p4rt_app:runtime_package_test"}},
                   "testResult": {"status": "PASSED", "cachedLocally": True,
                                  "testActionOutput": [{"name": "test.outputs__outputs.zip",
                                                        "uri": archive.as_uri()}]}}]
        return events, directory.parent

    def test_cached_test_output_event(self):
        events, expected = self.output_events()
        self.assertEqual(test_directory(events, "//p4rt_app:runtime_package_test"), expected)

    def test_actual_unpacked_cached_event(self):
        events, expected = self.output_events()
        receipt = expected / "test.outputs/installed-packages.json"
        receipt.write_text("{}")
        output = events[0]["testResult"]["testActionOutput"][0]
        output["name"] = "test.outputs/installed-packages.json"
        output["uri"] = receipt.as_uri()
        self.assertEqual(test_directory(events, "//p4rt_app:runtime_package_test"), expected)

    def test_unpacked_name_wrong_uri(self):
        events, _ = self.output_events()
        events[0]["testResult"]["testActionOutput"][0]["name"] = "test.outputs/installed-packages.json"
        with self.assertRaises(ValueError):
            test_directory(events, "//p4rt_app:runtime_package_test")

    def test_executed_test_output_event(self):
        events, expected = self.output_events()
        events[0]["testResult"]["cachedLocally"] = False
        self.assertEqual(test_directory(events, "//p4rt_app:runtime_package_test"), expected)

    def test_wrong_logical_key(self):
        events, _ = self.output_events()
        events[0]["testResult"]["testActionOutput"][0]["name"] = "test.outputs/outputs.zip"
        with self.assertRaises(ValueError):
            test_directory(events, "//p4rt_app:runtime_package_test")

    def test_wrong_uri_basename(self):
        events, expected = self.output_events()
        wrong = expected / "test.outputs/wrong.zip"
        wrong.write_bytes(b"fixture")
        events[0]["testResult"]["testActionOutput"][0]["uri"] = wrong.as_uri()
        with self.assertRaises(ValueError):
            test_directory(events, "//p4rt_app:runtime_package_test")

    def test_wrong_uri_parent(self):
        events, expected = self.output_events()
        wrong = expected / "outputs.zip"
        wrong.write_bytes(b"fixture")
        events[0]["testResult"]["testActionOutput"][0]["uri"] = wrong.as_uri()
        with self.assertRaises(ValueError):
            test_directory(events, "//p4rt_app:runtime_package_test")

    def test_nonlocal_test_output(self):
        events, _ = self.output_events()
        events[0]["testResult"]["testActionOutput"][0]["uri"] = "https://example.invalid/outputs.zip"
        with self.assertRaises(ValueError):
            test_directory(events, "//p4rt_app:runtime_package_test")

    def test_ambiguous_test_outputs(self):
        events, _ = self.output_events()
        outputs = events[0]["testResult"]["testActionOutput"]
        outputs.append(outputs[0])
        with self.assertRaises(ValueError):
            test_directory(events, "//p4rt_app:runtime_package_test")

    def test_missing_test_output(self):
        events, expected = self.output_events()
        (expected / "test.outputs/outputs.zip").unlink()
        with self.assertRaises(ValueError):
            test_directory(events, "//p4rt_app:runtime_package_test")

    def test_multiple_test_results(self):
        events, _ = self.output_events()
        with self.assertRaises(ValueError):
            test_directory(events + events, "//p4rt_app:runtime_package_test")

    def test_failed_test_result(self):
        events, _ = self.output_events()
        events[0]["testResult"]["status"] = "FAILED"
        with self.assertRaises(ValueError):
            test_directory(events, "//p4rt_app:runtime_package_test")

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
