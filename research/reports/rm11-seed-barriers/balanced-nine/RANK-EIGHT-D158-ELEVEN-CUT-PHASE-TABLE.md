# Rank-six phase table matches exact controls

For a quadratic phase on the seven-cube, the polar matrix depends only
on its 21 quadratic coefficients. Use those bits to index an exact
table of size 2^21. The entry encodes the unique nonzero radical vector
when the matrix has rank six, together with the quadratic part of the
phase at that vector. The linear part adds one parity. A small
256-entry table converts axis and constant values into offsets for the
21 pair evaluations.

The chart-38 k9 control checks 265,084 table answers against the
elimination code and reproduces the exact pin strings and terminal
counters. On chart 21 k10 residue 0 modulo 32, the fast table reproduced
the exact local terminal counters (including more than 403 million
phase-prefix rejections) and the complete 443,253-row quotient input
byte-for-byte. The independent Python control compared 16,000 radical
and parity computations against brute-force radical enumeration.

```sh
g++ -O3 -std=c++20 m31-phase-table.cpp -o bin/m31-phase-table
python3 phase-table-control.py
ORBIT_MASKS=1 PHASE_TABLE=1 VALIDATE_PHASE_TABLE=1 RIGHT_XOR_GATE=1 RIGHT_START_GATE=1 PHASE_PREFIX=1 \
  bin/m31-phase-table 7 9 12 0 1 <original/rep-11-7-38.base
bash run-local-durable.sh 21 10 82 0 32 m31-phase-table
```

The diagnostic elapsed time includes different stages from the prior
end-to-end timer, so this does not claim a measured speedup. The
aggregate audit accepts complete single-variant partitions only and
tests the exact equality of overlapping shard counters. This checkpoint
introduces no new chart exclusion or Lean certification of the search.
