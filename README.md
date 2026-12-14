# PINS Infrastructure
# dummy change
This repository contains infrastructure and libraries that assist in testing P4
Integrated Network Stack (PINS) switches.

## Merge queue CI

`.github/workflows/merge-queue.yml` reuses `ci.yml`, `production-runtime.yml`
on `merge_group` events for `main`. The stable `Bazel merge queue`
check passes immediately on PRs, so the existing PR Bazel checks remain
optional. On queue commits it requires every reused Bazel workflow to succeed;
failure, cancellation, skipped jobs or missing results do not pass.
The existing Bazel targets, architecture coverage and artifacts are retained.

After merging this change, a repository administrator must:

1. Keep **all existing required PR checks and their app bindings**. Add
   `Bazel merge queue` with GitHub Actions as its source; do not require the
   individual optional PR Bazel jobs instead.
2. Enable **Require merge queue** for `main` in the same branch protection
   or ruleset. Choose a status-check timeout of **360 minutes**, allowing
   time for Bazel execution and runner startup.

Approve EasyCLA's merge-queue read permission if the installed GitHub App has
a pending permission request. See the
[EasyCLA merge queue guide](https://docs.linuxfoundation.org/lfx/easycla/v2-current/configuring-merge-queue-on-github-for-branch-protection).

Both the full test suite and production-runtime workflow are required on queue
commits. Their concurrency groups remain separate. Queue jobs have a
300-minute limit; ordinary jobs retain their 360-minute default.

Before broad rollout, enqueue a small PR and confirm Bazel validates the combined
merge-group SHA, the existing required acknowledgements report non-failing
results, and legacy test/scan jobs do not execute on the queue ref. This PR
does not change repository settings or deploy/update any external app.
