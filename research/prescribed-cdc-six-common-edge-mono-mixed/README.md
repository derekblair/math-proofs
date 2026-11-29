# Common edge with disjoint exterior (1,5) versus (2,4) or (3,3)

Conditional on the exact rooted four/five-mark definitions and
catalogues and the robust unconstrained-relative five-mark theorem.
We treat a single common edge where one endpoint has exterior supports
partitioning the labels into one and five, and the other partitions
them into two and four or three and three. The support partitions
force both endpoints to be leaves of the common Steiner
intersection, so that intersection is exactly the edge. The
five-support exterior arm may be thin, horizontal-rich, or
vertical-only-rich.

Contract the singleton support twig to one leaf labelled x without
changing its unique stem load or the clip of the two cut costs.
Put its label at coordinate 0. If x occurs in the opposite two-support
arm, its normalized scalar profile cannot be full, since that would
give a pure pair translation period. The exact scalar cut theorem
bounds its costs by 2 individually and by 3 in sum. The other
opposite exterior arm excludes x, so grafting it leaves both
endpoint costs at most 2 (ordinary Lean EdgeMonoMixed). The
mono endpoint contributes only (1,1) at the x cut. This is
already incompatible with robustness. In the two remaining
cases, x belongs to the opposite four-support or three-support arm.
There is a unique relative support arrangement for each choice
up to the common relabeling; the stabilizer on the five other
labels is S2 times S3.

For a thin five-support profile use its literal color/cut catalogue.
At the mono endpoint, normalize the joint stem to 1 and one choice
of mono leaf color to 2. The outside five-arm stem then is 3. Apply
the corresponding palette to its normalized loads. Add the mono
color and the other palette choice by the simultaneous swap 2↔3.
The sixth coordinate is forced by XOR, so the full physical
endpoint uses 1024 points. The opposite endpoint is compiled
from the exact two/three/four profile catalogue, with the same
palette convention, complete physical masks, and paired cut
bounds. Of 148,352,304 eligible relative comparisons, 1,319,954
pass the necessary singleton cuts; all already intersect in
physical color. An independent Python check covers 879 literal
mono color/cut compilations.

For a rich five-support profile the opposite endpoint is still
one of those fixed known small states. For each, compute a
permissive 256-point no-match mask for the unknown five-arm: take
exactly the normalized points whose graft with mono color 2 is
absent from the opposite endpoint, and intersect this with its
local tau image (a true profile is always invariant under tau).
Color 3 need not be tested separately, since the complete
opposite physical profile is invariant under the global swap.
For each of the 16 paired local cut masks, enumerate candidate
clipped cost pairs for the five-arm. Both choices for assigning
label x to a terminal side must survive robust cut tests after
grafting the mono leaf; encode the resulting monotone constraint
by the antichain of complements of minimal demanded pairs.
The Python audit regenerates the entire exact target list from
5,358 literal eligible opposing states: 697 distinct masks with
paired cut conditions, byte-identical to the C++ after whitespace
normalization.

The rich backwards pass follows the only rich-child chain to its
first rich birth, using the known exact five-mark catalogue for all
thin side children and terminal births. Two rich children would
produce a full profile, an already excluded pure pair period.
For a side twig, choose a same-support lower color stencil with an
upper cut envelope, giving a safe color/cap relaxation. Invert both
normalized fork orientations universally on the lower stencil
and propagate the conservative paired cut demands; this never
increases the target mask cardinality. Saturate every equal-size
subgraph before descending. A parent of a rich child necessarily
contains a horizontal line, so a V-only target needs only direct
first-birth testing. Both H and V direct births are considered.
Local arithmetic for reverse cut propagation is in ReverseCut.lean.

The rich scan starts at 146 canonical targets, visits 926 exact
canonical reverse masks, and probes 6,368,175 stencil transitions.
There are 1,010,139,825 rich-birth probes, of which 4,748 pass
color containment; none satisfies the necessary paired cut
demands, direct or inherited.

The theorem therefore excludes the stated scope with ANY exterior
five-support profile. It does not treat two (1,5) endpoints,
overlapping exterior supports, a larger common intersection, or
the general six-mark problem. The terminal finite computation
uses C++; the algebraic/cut controls are separate ordinary Lean checks.
