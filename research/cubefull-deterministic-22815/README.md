# Deterministic cubefull consecutive-pair listing: exponent 0.22815

In the same exact bit-operation listing model as the previous 0.2285 result, the algorithm lists all pairs of consecutive positive cubefull integers up to X in X^(0.22815+o(1)) operations. In the exceptional strip branch, collect all positive integer exception constants, then use one global product/remainder tree to isolate prime factors of valuation exactly four. This replaces a per-exception scan. The full twelve-case dispatch is certified at 4563/20000.

Run `sh REPLAY.sh` with Python 3. The cold certificate checker uses the standard library and exact rational arithmetic. The recorded tape has 46,541 entries, of which 33,814 are strict rational infeasibility witnesses. The checker visits 364 subdivision nodes, reaches depth 28, and consumes the complete tape. `propose.py` is an optional, non-proof emitter and uses SciPy; the replay does not use it. `proof.md` gives the new arithmetic and bit/storage accounting; the inherited strip proof is in the sibling `cubefull-deterministic-2285` directory.

This is a complexity bound with a replayable dispatch certificate, not the discovery of a cubefull pair, a benchmark, a Lean proof, or a claim of historical priority.
