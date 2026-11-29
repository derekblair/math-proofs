# Verification and replay

[EXCLUDE-S4.md](EXCLUDE-S4.md) gives the exact minimum-counterexample
statement and a branch map. This is not a solution to height six.
The structural proof is on paper. Exact finite censuses are scalar
arithmetic, not enumeration of union-closed families. No priority
claim is made. The ordinary 12-element and triple bounds are
published inputs: [Vučković–Živković](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf)
and [Vaughan](https://combinatorialpress.com/jcmcc-articles/volume-049/three-sets-in-a-union-closed-family/).

From this directory run `bash replay.sh` with a C++17 compiler
and Python 3. This builds the four independent arithmetic checks
and replays the direct p=1 check. No solver, stochastic search or
network access is required. All four C++ checks return zero
residual profiles in the stated ranges. Start/end sizes and cutoffs
are part of the branch proofs.

With Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612,
run `lake env lean /absolute/path/to/DeficitTwo.lean` and
`lake env lean /absolute/path/to/S4Arithmetic.lean` from Mathlib.
The first checks exact finite-set/cardinality arguments for the
asymmetric branch and the second checks the three p=1 scalar
censuses. The p=2 census code and ambient paper reductions are
not end-to-end Lean.
