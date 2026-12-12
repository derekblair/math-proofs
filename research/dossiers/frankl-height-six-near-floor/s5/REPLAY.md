# Verification and replay

[EXCLUDE-S5.md](EXCLUDE-S5.md) gives the exact statement and case map.
This is a lower bound for a smallest counterexample, not a solution
to height six or an end-to-end Lean proof. The structural reductions
are paper. The finite cases are scalar arithmetic, not a census of
union-closed families. Their range cutoffs are given in the proofs.

From this directory run `bash replay.sh` with C++17 and Python 3.
No solver, random choice or network access is needed. Run
`lake env lean /absolute/path/to/S5Arithmetic.lean` with pinned
Lean 4.34.1 from Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
Only the p=1 scalar tests and the reused p=0 finite-set lemma
from the preceding band are currently checked in Lean.

The ordinary 12-element and triple bounds are published inputs:
[Vučković–Živković](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf)
and [Vaughan](https://combinatorialpress.com/jcmcc-articles/volume-049/three-sets-in-a-union-closed-family/).
