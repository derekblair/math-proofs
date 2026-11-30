# Two-edge B=0 core, disjoint small ends, thin five-mark middle arm

This packet handles exactly two common edges forming a path. The
two exterior arms at either endpoint support disjoint partitions
of types (2,4) or (3,3).
The exterior twig at the middle vertex supports five marks and
its exact local profile has no complete H or V line ("thin").
Every robust such tree has a nowhere-zero Klein-four flow. No
height or multiplicity bound is imposed. Combine with the
rich-five middle proof and the middle-one through middle-four
proofs for arbitrary middle support with both endpoint partitions
of those types.

## Actual profiles and robust cut envelopes

All profiles are exact, stem-normalized Klein-four profiles.
All physical forks consider both actual child palette orders
and use exact addition of marker loads. The two groups at
either endpoint are disjoint, so their XOR is also their OR.
One normalization pins stem A on the right common edge.

As in earlier local certificates, an ORIGINAL rooted branch
with a pure two-label translation period would solve by
globally merging that pair, applying the established ordinary
robust-five theorem, then restoring both balanced labels using
its period. No abstract lower subset is used to infer a
period in the real profile. The ordinary exact four-mark
catalogue handles each endpoint arm at its exact support of size 2, 3 or 4.
The certified ordinary 51,807-record five-mark catalogue
contains 3,257 canonical full-support thin rows, independently
selected here with their cut codes. It covers all possible
physical nonperiodic thin middle branches modulo five-mark
permutation, by the established five-mark finite closure.

Each exact profile is assigned to an inclusion-minimal allowed
same-support lower stencil. For each stencil choose the
coordinatewise Pareto upper union of the actual paired cap4
cuts of its members. The input ordinary profile data already
use Pareto upper pairs for each mask. At every fork take the
correct paired min-plus cost, and preserve masks on all six
marks. At the final edge cut test all 31 complementary pairs,
checking both outside pin sums for each within the upper
envelopes. Coarsening target profiles downward or cut caps
upward can only introduce false survivors; it never excludes
a true robust nonflow configuration.

We use the corresponding small stencils (one/two-mark as
appropriate, six for three-mark, 201 for four-mark) and
17,595 five-mark middle stencils. Independent 2×2×2 occupancy
checks all geometry patterns for all three endpoint pair families.
The middle stencil alone can be canonicalized under the stabilizer
of the two unordered endpoint partitions and middle support:
apply that relabeling to every literal branch and consider all
endpoint cohort choices (no assumption that their assignment
is equivariant). Middle cohorts were expanded by all relabelings
of the canonical exact row simultaneously with its chosen stencil
and cuts, so their coverage does commute with the stabilizer.

## Exact inverse and refinement

Write X,Y for the left/right profiles at their endpoint forks.
One middle palette order demands L(X)+R(q) ∩ Y nonempty.
The other is the global tau of the first. Since Y is tau-closed,
one can test precisely all allowed q by computing Y+L(X) and
asking whether R(q) lies in that exact difference set. Lean
checks the packed XOR cancellation and tau identities. A
separate exhaustive direct graft uses both literal local
palette orders and independently reproduces every one of
the raw inverse survivor rows. It is a slower cross-check.

Three finite runs cover all endpoint patterns. The asymmetric
and two (2,4) runs use a 256-word inverse index to eliminate
stencils incompatible with the exact inverse targets in bulk,
without changing the pairs considered. Run totals are:

| Partitions | Geometries | Implicit coarse tuples | Coarse candidates | Cut-feasible exact refinement nodes | Final survivors |
|---|---:|---:|---:|---:|---:|
| (3,3)/(3,3) | 3 | 19,281,888 | 144 | 46,516 | 0 |
| (2,4)/(3,3) | 5 | 485,521,128 | 299 | 126,570 | 0 |
| (2,4)/(2,4) | 9 | 1,358,887,635 | 89 | 33,682 | 0 |

Refine the four endpoint stencil choices over every member profile,
pruning only under the still conservative caps and colors. At each
surviving exact endpoint combination compute the exact allowed middle
subset; each actual member of the chosen middle cohort must have its
entire profile in this subset and satisfy every one of the 31 paired
cut bounds. This is precisely disjointness after the physical graft,
not a marginal projection. The finite calculations are exact
external C++, not an end-to-end Lean graph proof.

## Replay

With Lean 4.27.0 and GCC C++20, LE=/path/to/lean ./replay.sh
(optionally pass the exact four-mark cap table). By default
it reads the published predecessor's four-mark shards.
DIRECT=1 also runs the slower independent graft and compares
all 144 raw survivors. ./provenance.sh recreates the data
from the adjacent repo's pinned five-mark closure sources
or checks and reads the pinned Overlap-Four-Vertical-Terminal
archive if passed as the sole argument. The compact ASCII
fragments contain only the exact full-support thin section.
