# Six-mark triple-supported sister arms with an arbitrary caterpillar third arm

Let a literal cubic marked tree have six distinct marks and every cut
separating marks of size at least four. Suppose some trivalent vertex
has two rooted arms each carrying exactly three marks, and its third
arm is a caterpillar: a rooted cherry followed by a shaft with
monochromatic side twigs. Then a proper nonzero Klein-four edge
coloring exists whose aggregate load is zero at every mark. The first
two rooted trees, and the shaft length, are arbitrary. This closes
the indicated three-cherry geometry, not the whole three-cherry or
six-mark conjecture.

## Three-mark bases and exact matching

Normalize a rooted tree's stem to 1. Its exact profile consists of
the attainable xor loads at the marks. In the Klein four group their
xor is 1. The two children at a fork see the other two nonzero hues
in either order. Apply the corresponding actual palette permutations
to the two exact child profiles, then take all xors and unite both
orders. Also track the clipped pinned costs of binary terminal cuts:
the subtree cost includes its stem, keeping the outside endpoint at
side zero (side one is obtained by switching the label mask). Sum the
two child costs at either fork pin and add one for a crossed outside
stem. Clipping at four is a congruence for this min-plus update.

A literal twig whose profile is invariant under a pair's two
independent hue translations already gives a whole robust six-mark
flow: merge that label pair, apply the earlier robust five-mark
theorem, then use the period in the original twig at its actual
stem hue to fix both split loads. The five-mark quotient cuts are
original six-mark cuts, and every other marker load is unchanged by
the two translations. Thus no actual rooted twig in a hypothetical
counterexample has such a period.

With only three marks there are sixteen normalized load vectors
(the third load is fixed by the first two), and eight binary masks.
The exact joint period-free rooted closure has 118 labeled states,
including 106 with full three-mark support. The primary C++ local
closure and independent literal coordinate checker regenerate these
states. The separate Python calculation regenerates the little
16-point table and validates all its embedded Lean rows.
TriBasis.lean checks finite table closure via native_decide and proves
the typed arbitrary-depth induction. Its finite computation explicitly
uses the Lean compiler axioms; the graph proof and C++ joins are not
claimed to be end-to-end in Lean.

The relative overlap of two three-label supports may be 0,1,2,3.
Fix the first support to {0,1,2}; the other configurations are
{3,4,5}, {0,3,4}, {0,1,3}, {0,1,2}. Every shape up to a common mark
permutation occurs in one of these cases. For each, take the product
of the two exact full-three rooted tables and compute the actual fork
where they meet. Among the 44,944 labeled input combinations, 22,360
are period-free at the fork; there are 1,843 canonical joint seeds.
Every seed's profile width is at most 450, since a K-free triple's
width is at most 15 and the fork uses two products. There is no
restriction on the actual rooted shapes used to obtain these seeds.

## Exact width separation along the third shaft

Start from the sister fork on the left and mixed cherry on the right.
A monochromatic cherry can be suppressed to its mono label with
the same exact profile and all pinned cuts. Repeat at the far end
as necessary. If no mixed cherry survives, the whole third arm was
monochromatic. That arm cannot introduce a new mark because its
single stem cut would separate that mark from the others. If its
mark was already in the sister supports then the entire arm can be
replaced by a mono leaf: in this exceptional geometry the two sisters
must be disjoint in order to have all six marks. One sister then
contains none of its marks in the other two arms
so cutting its single stem separates three
marks, contrary to robustness. Therefore the right mixed seed is
necessary. Intermediate mono side twigs have identical normalized
profile and pinned costs to the corresponding single leaves.

At every separating edge, a common exact normalized load vector on
its two branches gives a whole-tree flow. Their stems can both be
set to 1, and the common vector cancels coordinatewise. In a
hypothetical exception the two widths sum to at most 1024. Apply
Separator.lean along the sequence of shaft edges (left initial
width ≤450, right final width two). Either an edge has both widths
at most 512, or moving one step to the right crosses 512 in the
left profile while the new right profile is small, and the old
left profile was small. In the latter case the offending left
state is one mono graft on a small left rooted twig, has width
513..1022, and is compared to the small right twig at that edge.

Each mono append injects a copy of the old exact profile into the
new, hence width is nondecreasing. Consequently the exact left
closure from all seeds over every mono label, restricted to width
≤512 and no pure period, includes all needed left halves of arbitrary
physical length. We use the independently verified 206,628-state
right closure from All Caterpillars, archive SHA256
dece52ae35d88d63b1bb17e0f9e74adba9cb05c751b1d83d8e26046f8f1d11fe.
No source generation limit is an assumption about actual lengths;
only the saturated loops certify the theorem.

## Joined certificate and replay

The exact left closure has 227,728 joint states. A second implementation
completely independently decodes physical coordinate permutations,
validates all left closure transitions and regenerates the overwide
grafts (496,912 distinct). For each case the primary checker pairs the two local state
families across all relative label bijections. First test the necessary
singleton cut condition: for each singleton label and for each common
outside pin, the two branch costs must sum to at least four.
This is valid by freely optimizing a temporary degree-two subdivision
pin on the joining edge. Then test intersection of the actual full
color profiles; summed widths over 1024 already imply an intersection.
Both exact scans (132,656,449 balanced and 166,893,068 jump group placements) finish with no disjoint profiles under the singleton
gates. The reproducible exact counts are in EDGE.log and JUMP.log.

Use little-endian C++20 and Lean 4.27:
`LEAN=/path/to/lean bash replay.sh /path/to/extracted/caterpillar-packet`.
CATERPILLAR_DATA can supply the already regenerated right data; its
digest is always verified. Main replay regenerates and verifies all
left data, both full joins, the Python local table and the two Lean
files. Use a unique TMPDIR with at least 220 MiB space.
