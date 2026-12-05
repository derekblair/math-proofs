# Two-edge common path: disjoint 1+5 end and small opposite end/middle

Take a robust six-mark trivalent tree whose common core consists of
exactly two edges. Suppose one endpoint splits into disjoint supports
(1,5), with left singleton x, and the opposite endpoint splits into
(2,4) or (3,3). Suppose the middle twig uses one or two marks.

* If the five-mark arm is thin (its exact normalized profile contains
  no complete H or V line), there is a genuine Klein-four flow.
* With a monochromatic middle and opposite split (2,4), if x belongs
  to that TWO-mark group, the same conclusion holds for ALL profiles
  of the five-mark endpoint arm. All other rich cases are outside
  this conclusion.

No branch order, depth or multiplicity is bounded. A monochromatic
twig at fixed stem has exactly the total stem as its one mark load,
and its paired pinned cut is (0,1) or (1,0) depending on the mark side.

## Rerooted exact environment

Reroot at the real stem of the five-mark arm opposite every
other branch. Build the opposite endpoint fork in the physical
tree from its two exact small-arm profiles. Graft the actual
middle branch, then the singleton x. Each graft uses both actual
child palette orders and exact XOR; the sixth packed coordinate
is forced by the known total stem. Take the complement of the
exact zero-load fiber at x to get a five-mark allowed set T.
If the actual five-arm profile is not contained in T, the two
sides of its stem have a genuinely identical load vector
(and zero at the mark absent from that arm), giving a flow.

Every cap4 cut is produced by the same physical paired min-plus
recurrence. The final stem test sums identical pins; testing every
one of the 31 global bipartitions in both orientations includes
both placements of the omitted x. Cut cap data for a fixed
small profile can only overestimate actual possibilities, after
taking per-mask Pareto unions. The required all-cuts criterion
never asserts a correlation of such upper witnesses.

The through-five theorem allows one to exclude any genuine
original arm whose exact profile has a pure two-mark period.
One merges that pair in the full graph, then uses its period to
restore the equal-and-opposite discrepancies in the real arm.
This is not an inference from a lower stencil. The exact
ordinary small profiles and cap pairs are extracted from the
previous four-mark catalogue. The true five-target T is also
tested for scalar cut consistency: on any nonconstant supported
local cut its actual scalar outputs have B,C; if neither 0 nor
A occurs, cap is at most (1,1), if only 0 is present among
0,A at most (2,1), if only A, at most (1,2); otherwise use
permissive (4,4). These are the established exact scalar cut
recovery implications. Any actual profile contained in T has no
larger cap than these, as its scalar word sets are subsets.

## Exhaustive thin and unrestricted narrow subcases

The earlier five-mark exact thin catalogue supplies 3,257
canonical full-support profiles with their corresponding
paired cap envelopes. Direct load/cut dominance uses a labelled
cohort stencil only to reject; any remaining real constrained
member must be tested with its exact whole profile and its
own cap envelope. The inverse colour index precomputes the
bits of all stencils containing each forbidden load; bulk
elimination is exactly equivalent to subprofile containment.
Geometry auditors use the middle mark-count distributions
over x, its opposite-end arm group excluding x, and the other
opposite-end arm group:

| Opposite split | Middle support | Geometries | Environments | Scalar-compatible | Thin ghost |
|---|---:|---:|---:|---:|---:|
| (3,3) | 1 | 3 | 10092 | 2674 | 0 |
| (3,3) | 2 | 5 | 50460 | 16006 | 0 |
| (2,4) | 1 | 6 | 162198 | 29431 | 0 |
| (2,4) | 2 | 9 | 729891 | 209994 | 0 |

In the third table row, the three placements with x in the
opposite TWO-support group also have NO target containing a
complete H or V line after scalar cap tests; therefore arbitrary
actual five-arm profiles are covered there. The other rich masks
are deliberately left open by this certificate. Lean verifies a
literal palette control for the two-colour zero-fiber projection.
The large finite terminal checks are external exact C++.

Replay: LE=/path/to/lean ./replay.sh [four-mark-cap-table]. If
omitted, read the adjacent repository's four-mark state shards.
With GNU tools, GCC C++20, Python 3 and Lean 4.27.0. Data are the
same compact thin-only projection as the earlier middle-five
proof; provenance.sh independently recreates them from exact
hashed predecessor sources (or pass the pinned earlier archive).
