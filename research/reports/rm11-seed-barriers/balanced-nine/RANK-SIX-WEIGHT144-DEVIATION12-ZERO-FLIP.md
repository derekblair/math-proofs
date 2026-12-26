# Deviation twelve: the zero-flip branches are excluded

This is a written reduction with exact finite replays for the
rank-six weight-144 branch of Lou–Xu–Wang Open Problem 1
(balanced nine-variable nonlinearity 242). Along with the
[one- and two-flip cases](RANK-SIX-WEIGHT144-DEVIATION12-ONE-TWO-FLIPS.md)
and [higher flip counts](RANK-SIX-WEIGHT144-DEVIATION12-HIGH-FLIPS.md),
it excludes all deviation-twelve cases of this profile.
Larger deviations and the complete profile remain open.
This is not a Lean verification.

## Census and smaller cases

As in the preceding reports, use m for the number of low V
entries and q for the cardinality of the ternary-active set.
There are three non-origin V rows, of combined occupied
weight 114 - m/2. The complete scalar frontiers for zero
flips are:

| Affine dimension | Compulsory q | Low counts m |
|---:|---:|---|
| 4 | 12 | 16, 20, 24, 28 |
| 4 | 24 | 24, 28, 32 |
| 5 | 12 | 16, 20, 24, 28 |
| 5 | 18 | 20, 24, 28 |
| 5 | 24 | 24, 28 |
| 5 | 30 | 32 |
| 6 | 21 | 24, 28 |
| 6 | 24 | 24 |

Pure exterior hyperplane constraints and signed joins
eliminate the small-surplus cases. The other scalar checks use
the exact small-row atlas: any row has at most half the surplus
many exterior tags, and at least one row has at most a third
rounded down. A pure exterior hyperplane requires an even
number of at least two tags on it. With three pure planes
outside the same affine four-flat, a row needs at least three
tags, since every coordinate lies on at most two of the three.
For fixed marks, signed Walsh inversion and the literal
local low menus give all possible full row magnitudes.
The replay either disproves the required small row or uses
the exact scalar profiles to exclude all triples.

At dimension five, q=12 and m=28, every row needs at least five
exterior tags and any row with exactly five needs at least one
interior six. There are at most 16 exterior tags together.
If all have five, the three required sixes exceed one remaining
interior low; if a row has six, no interior lows remain, but
the other two still require sixes. At dimension six, q=21 and
m=28, the marked atlas leaves 13 possible row profiles and no
triple with compatible total weight and counts of interior
sixes and tens.

## Exact orientation in the final three branches

Scalar profiles alone do not exclude the final three branches.
The tests enumerate the full 64-entry magnitude rows for every
marked tag representative, then rejoin their relative positions
under the full affine automorphism group of the mean table.

To obtain the marked representatives, start with no tags and
adjoin one unmarked exterior position at a time. Preserve the
original mean in the tag color, rather than using a common
color for a tagged -8 and a tagged 4. Reduce at each size by an
exact affine color isomorphism check. The actual tagged row
satisfies the pure-hyperplane count restrictions, so prune
those only after the full tag set is chosen, never while
augmenting an incomplete set. Map every returned row back to
the same original coordinates using its recorded basis map.

The automorphism census assigns images to an ordered affine
basis, maintaining distinctness and checking the mean on
the entire span after each added basis point. Every valid
permutation is visited exactly once. Greedily adjoin a
permutation as a generator if it is not yet in the subgroup
closure. Compare the subgroup size with the full census.
Expand each partner row by breadth-first application of
these generators, retaining distinct magnitude rows. The
first row can stay fixed at its atlas representative:
a common automorphism of the three rows preserves every
constraint.

At a pure exterior position the three rows can have zero,
two, or three tags, never exactly one. Consequently, for
two masks A and B, a third mask has form
(A xor B) union some subset of (A intersect B). Each tag
contributes exactly one surplus unit there. For each such
mask with the required count, the join checks all interior
positions using the complete exact cost bitsets. The row
weights have already been checked in the scalar triple.

| Affine dimension | q | m | Mean automorphisms | Scalar triples before orientation | Valid oriented triples |
|---:|---:|---:|---:|---:|---:|
| 4 | 12 | 28 | 3,538,944 | 3 | 0 |
| 4 | 24 | 32 | 196,608 | 3 | 0 |
| 5 | 18 | 28 | 8,192 | 11 | 0 |

For dimension four, q=12 and m=28, the finite row atlas
checks through six tags. All rows have at least four tags.
If one row were larger than six tags, the other two must
have exactly four, and total surplus 16 means at most
one low remains inside. The replay tests these two
remaining scalar possibilities (7 or 8 tags in the
large row), including the formula
weight = 30 + (3T + F - e)/2 for that row, and excludes
both. Thus the orientation atlas's cap of six is sufficient.

## Replay

Run **python3 rank-six-144-t12-zero-flip.py** in this directory
with a C++20 compiler. It computes the affine support and
marked shapes, recomputes every scalar root, and checks all
remaining cases. The exact orientation stage uses
**rank-six-144-t12-aut-generators.cpp**,
**rank-six-144-t12-row-dump.cpp**, and
**rank-six-144-t12-oriented-join.cpp**.
