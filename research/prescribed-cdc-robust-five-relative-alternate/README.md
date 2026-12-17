# Independent five-mark relative cut replay

This supplements the [all-demand proof](../prescribed-cdc-robust-five-relative/README.md).
It discards the complementary cut-pair Pareto constraint, using only
a separate maximum for each of the 32 masks (30 nontrivial).
This is a looser model: coordinatewise monotonicity means any
actual attainable cut is at most its propagated bound. Thus it
can add apparent obstructions but cannot remove a genuine one.

For the unrestricted palette screen, this checker directly uses
all six permutations of the three nonzero colors, instead of
the primary checker's three action representatives under the
known fixed-stem involution. The underlying exact flux closure
is shared; only cut-envelope handling and palette hull calculation
are varied. Exact run: 15,279,955 cut-possible split profiles,
twenty more than the main certificate, yet precisely the same
26 admissible giant/tiny rows, with no outside type. Both
profiles and all missing palette points agree literally even
before applying the tripod contradiction. No fixed-stem result.

Run `bash research/prescribed-cdc-robust-five-relative-alternate/replay.sh`
from the repository root. This is native C++ arithmetic and a
separate Python audit, not an additional Lean theorem.
