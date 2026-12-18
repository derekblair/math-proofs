# Portable source and exact finite receipts: Sumner order 20, 9–17 leaves

Use Linux, Bash, Node.js, Python 3.11+, GNU coreutils, util-linux flock, and a C++17 compiler. In a newly unpacked source copy, check `sha256sum -c FILES.sha256`; then run:

```sh
N20_WORKERS=4 bash replay-complete20.sh /some/scratch/data-and-logs batch
```

See `START-RESTART.md` for independent recovery at an interrupted step. No width above six is needed for these strata; any timeout or hash mismatch fails rather than certifies a row. The original primary run and its additive contiguous repairs were executed separately, under the same bounded components and audit; this equivalent convenience driver was not used to launch a second full sweep. Original generator, solver and endpoint receipts are in `receipts/`, with each leaf’s complete per-shard manifest in its own file. Raw/score streams are independently reconstructible from the code and inputs, not materialized or included.

To audit signed counts and reproduce every terminal structural certificate directly:

```sh
python3 census20.py | diff - full20-source/CENSUS20.log
python3 check-receipt20.py
python3 verify-high-multicore20.py receipts/TERMINAL-SHAPES.tsv \
  receipts/OPEN38-L9-17.ndjson receipts/MULTICORE.log | diff - receipts/INDEPENDENT.log
```

The `cold` mode selects the separately implemented unbatched first filter and all-root signed canonicalizer, preserving literal origin. No full cold order-20 replay is claimed here. Only run one mode per source directory/data destination at a time. The pure two-phase analytical terminal comparison is independent of code keys after alternate canonical equality is checked.

This archive certifies only L9–17. To join the full 20-vertex conclusion, use the separate L2–8 and L18–19 baseline already filed at the pinned #270 head in `PROOF.md`. Neither this execution nor the baseline is an end-to-end Lean verification.
