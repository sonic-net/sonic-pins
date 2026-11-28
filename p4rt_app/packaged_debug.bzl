"""Keep installed P4RT debug symbols self-contained, even with CLI split DWARF.

The deployment rule extracts debug sections from the linked ELF only. A raw
-gsplit-dwarf copt leaves skeleton units referring to build-tree .dwo files,
which are not inputs to that extraction or members of the installed debug TAR.
Apply this transition only to installed binaries, including their dependencies;
ordinary P4RT development/test builds retain their caller's compilation options.
"""

def _complete_debug_options(options):
    return [option for option in options if not option.startswith("-gsplit-dwarf")] + ["-gno-split-dwarf"]

def _packaged_debug_transition_impl(settings, _attr):
    return {
        "//command_line_option:copt": _complete_debug_options(settings["//command_line_option:copt"]),
        "//command_line_option:cxxopt": _complete_debug_options(settings["//command_line_option:cxxopt"]),
    }

_packaged_debug_transition = transition(
    implementation = _packaged_debug_transition_impl,
    inputs = [
        "//command_line_option:copt",
        "//command_line_option:cxxopt",
    ],
    outputs = [
        "//command_line_option:copt",
        "//command_line_option:cxxopt",
    ],
)

def _packaged_debug_binary_impl(ctx):
    return [DefaultInfo(files = depset(ctx.files.binary))]

packaged_debug_binary = rule(
    implementation = _packaged_debug_binary_impl,
    attrs = {
        "binary": attr.label(
            mandatory = True,
            allow_single_file = True,
            cfg = _packaged_debug_transition,
        ),
        "_allowlist_function_transition": attr.label(
            default = "@bazel_tools//tools/allowlists/function_transition_allowlist",
        ),
    },
)
