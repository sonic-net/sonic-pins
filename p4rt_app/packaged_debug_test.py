"""Offline option-transform regression; does not build or launch ELF binaries."""
import ast
from pathlib import Path
import unittest


def option_function():
    # This pure Starlark function uses the Python-compatible expression subset.
    # Evaluate ONLY that AST node, never the transition/rule declarations.
    tree = ast.parse(Path(__file__).with_name("packaged_debug.bzl").read_text())
    function = next(node for node in tree.body if isinstance(node, ast.FunctionDef)
                    and node.name == "_complete_debug_options")
    namespace = {}
    exec(compile(ast.Module(body=[function], type_ignores=[]),
                 "packaged_debug.bzl:_complete_debug_options", "exec"), namespace)
    return namespace[function.name]


class PackagedDebugOptionsTest(unittest.TestCase):
    def test_cli_split_dwarf_removed(self):
        transform = option_function()
        self.assertEqual(transform(["-O2", "-gsplit-dwarf", "-g"]),
                         ["-O2", "-g", "-gno-split-dwarf"])

    def test_split_variant_removed(self):
        self.assertEqual(option_function()(["-gsplit-dwarf=split", "-Wall"]),
                         ["-Wall", "-gno-split-dwarf"])

    def test_other_options_preserved(self):
        options = ["-fPIC", "-gdwarf-5", "-Werror", "-DVALUE=1"]
        original = options.copy()
        self.assertEqual(option_function()(options), original + ["-gno-split-dwarf"])
        self.assertEqual(options, original)

    def test_no_options_still_full_dwarf(self):
        self.assertEqual(option_function()([]), ["-gno-split-dwarf"])

    def test_runtime_assertions_preserved(self):
        source = Path(__file__).with_name("runtime_package_test.py").read_text()
        for contract in ['require(not without["found"]',
                         'require(with_symbols["found"]',
                         'main lacks parameter type information',
                         'debug main line mismatch', 'debug lookup source mismatch']:
            self.assertIn(contract, source)


if __name__ == "__main__":
    unittest.main()
