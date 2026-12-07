# Deterministic cubefull consecutive-pair listing: exponent 0.2281

In the exact bit-operation listing model of the preceding 0.22815 result, all pairs of consecutive positive cubefull integers up to X can be listed in X^(0.2281+o(1)) operations. Three new exact strip-width choices in the (3,4) orientation lower the cost of the binding branch. The method is a toric rank bound, not further subdivision of unchanged premises.

Run `sh REPLAY.sh` with Python 3. The solver-free checker consumes the complete 47,747-entry tape, proves 34,928 strict exact prunes and checks all 12 cases with 372 subdivision nodes (maximum depth 29). The independent integer control also verifies each new strip-width inequality. The optional tape generator `propose.py` uses SciPy, but its output is trusted only after the exact replay.

See the sibling `cubefull-deterministic-22815` for the inherited batching analysis and `cubefull-deterministic-2285` for the earlier strip proof. This is an exact complexity certificate, not a Lean formalization, an implementation benchmark, a historical priority claim, or the discovery of a cubefull pair.
