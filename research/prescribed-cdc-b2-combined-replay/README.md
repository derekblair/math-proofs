# Combined source-only replay

Run `LEAN=lean bash replay.sh` with pinned Lean 4.27 and a C++20 compiler.
The first verified source regenerates the full conditioned width-192
catalogue, a subset certificate, and its terminal check. This wrapper makes
only two orchestration changes: provide the same original source-directory
path after copying the replay script into a temporary directory, and copy
the verified minimum catalogue before the temporary computation is removed.
The second replay independently checks that catalogue hash before using it
for the asymmetric products. The third replay verifies the pair-corridor
lift. None of the proof source or tests is modified and no external data
download is required. A local exact restart may use `--cache directory`
containing the hash-pinned NARROW.out; the minimum is regenerated either way.
