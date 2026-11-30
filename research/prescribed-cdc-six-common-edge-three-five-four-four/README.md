# A single common edge: overlapping (3,5) versus overlapping (4,4)

In the established six-mark robust marked-tree reduction, this
completely excludes the common-edge geometry whose endpoints have
exterior support pairs (3,5) overlapping by two and (4,4) overlapping
by two, respectively. The five-support arm may be thin or rich at
arbitrary depth. Every exterior is proper and both unions contain all
six, so the common intersection is precisely this edge. No conclusion
about different endpoint pairs or larger cores is implied.

Normalize the (3,5) arm supports to 7 and 62. The 45 unordered
4+4 support-mask pairs whose union is 63 have eight orbits under their
stabilizer: (15,51), (15,54), (15,57), (15,58), (27,45), (27,46),
(27,60), and (30,57). The ordinary Lean geometry module verifies this
finite exhaustive reduction; swapping equal-size arms does not
change the complete two-orientation physical profile.

## Structural and algorithmic reductions

Use the pinned exact four-mark rooted catalogue for all three known
arms, excluding actual pure-pair periods by the robust five-mark
merge-and-restore theorem. The known three-support and four-support
color families are reduced to six and 201 stencils; each known original
contains its own selected stencil with a larger paired-cut envelope.
Each compiled opposing endpoint is shared across all candidates for
the known overlapping three-arm. For each of 16 literal old three-arm
load codes tabulate the corresponding available old five-arm loads
and their old tau conjugates. Their exact union over the known profile,
then complement, gives the inverse mask of any nonmatching old five-arm.

For each cut index 2m+x, the cut seen by the five-arm is m; the known
three-arm sees the low three bits. Impose both possible choices x of
side for missing mark 0, taking the exact clipped paired cost product.
A fixed clipped cut demand uses four known cap-code indices and one
sentinel. Precompute its exact 19×18³ lookup; the independent standalone
checker tests every one of the 110,808 entries against direct costs.
There are 1,024
literal physical controls, 128 per geometry, independently checking
all colors, all 31 cuts, inverse masks and all 16 demand codes.

## Thin exact terminal

Of 660,828 coarse rows passing necessary local constraints, the 37,368
literal inverse masks collapse under simultaneous label/cap permutation
to 13,888 canonical ones. The full unknown five-support thin family
has 298,615 literal members. Its cap equivariance under all adjacent
transpositions is tested exhaustively. The exact coarse containment
and cap stage retains 27,928 candidates.

Restore the actual known profile cohorts only at these candidates.
All 130,215,686 restored known triples share 2,760,118 distinct
opposing endpoint builds. The precise inverse tests 736,429,469
candidate probes, of which 41,317,190 are true color containments.
For every such containment verify exact paired cut compatibility
directly, using a single five-arm upper pair for both omitted-mark
placements at each cut. By monotonicity this is equivalent to
building the full demand envelope first; the ordinary Lean
monotonicity lemma and 1,654 direct-versus-full concrete comparisons
check that equivalence. No candidate survives the precise cut test.

## Arbitrary-depth rich exact terminal

3,329 coarse literal masks, 1,637 canonical, give 2,415 states in the
established one-rich-child backward closure. Mark every cut-possible
terminal birth, then follow all reverse color arcs regardless of cut
choices. Only 38 canonical initial masks remain, for which precisely
restore all actual known-arm cohort choices. The exact restoration
gives 183 literal targets, 139 canonical, and 203 reverse states.
All 206,632,529 terminal rich birth comparisons give just 240 color
containments and none are cut-compatible.

With the prior verified four/five rooted inputs, use
`./replay.sh ROOTED_FIVE_CATALOGUE ROOTED_FOUR_CATALOGUE` with GNU C++20,
Python, gzip, and Lean 4.27. The generated raw thin stream is compressed
in transit; its uncompressed contents are hash-pinned. The proof has
ordinary Lean geometry and local algebra, independent literal checks,
and a finite C++ outer terminal, not one single Lean-kernel theorem
about the whole graph problem.
