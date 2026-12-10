# Dimension 34: ordinary row law coverage in Lean

Lean proves that every physical ternary 4/4/4 ordinary row agrees, in every natural-valued weighted expectation, with a row in the supplied 215-law bank. The proof appends to the exceptional-row file and checks all 3,375 reduced addresses in 15 shards. The integer encoding uses radix 8,192; the ordinary row has mass 5,184.

Run `sh REPLAY.sh` in this directory with Lean 4.34.1 and the sibling exceptional-row directory intact. The exact concatenated source was checked in 57.02 seconds with 1,323,784 KiB peak memory. Both principal row-coverage theorems use only `propext` and `Quot.sound`.

This closes physical row coverage for both banks. This source does not connect the row theorems to the full grid/joint-hue argument or certify the earlier case atlas.
