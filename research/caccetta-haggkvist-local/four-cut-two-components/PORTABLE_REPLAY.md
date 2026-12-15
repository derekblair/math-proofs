# Source-only four-cut certificate replay

Run `bash replay.sh` to verify the package, recreate the four exact JSONL
certificate streams into an isolated temporary directory, and run the
stdlib Python verifier, size-two count, and exact control. The split
Base64 files are text transport of gzip-compressed certificate **data**,
not executables. The raw and transported manifests are both checked.
Set `RUN_LEAN=1` with Lean 4.27.0 on PATH and the pinned Mathlib checkout
(a3a10db0e9d66acbebf76c5e6a135066525ac900) available via `MATHLIB_ROOT`
or `LEAN_PATH` to replay the ordinary Lean signature and rational
inequality lemmas. See [the main proof](README.md) and
[the separate unique-nonedge exclusion](UniqueNonedge.md).
