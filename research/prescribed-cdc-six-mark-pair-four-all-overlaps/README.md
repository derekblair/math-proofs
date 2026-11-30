# Six marks with a two-mark and a four-mark sister arm

Let a physical cubic tree have six distinct marks and all marked
cuts of size at least four. At a trivalent junction let one rooted
arm have support exactly two marks, another exactly four, and the
third be a caterpillar arm: a rooted cherry joined by any shaft
with monochromatic side twigs. Then that tree has a proper nonzero
Klein-four edge coloring with all marked loads zero. There is no
length/size restriction on any arm, and their support overlap may
have size zero, one or two. This is not a statement about all
three-cherry geometries.

## Exact original inputs

Normalize an exposed stem to 1; retain all attainable marker XOR
load vectors. A literal twig with an actual pure pair period
already proves a robust six-flow: merge its two labels, invoke the
previous robust five-mark theorem, and restore the two split loads
by the period while fixing the actual stem hue and all other loads.
The five-mark cuts are retained original cuts. Thus every twig in
a hypothetical exception is nonperiodic.

Use the exact three full-two normalized profile/cut types from
the arbitrary-depth recurrence in PairBasis.lean. The four-mark
arm uses the pinned exact ordinary physical profile-and-cut table
four_mark_16digits.txt SHA256
92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7.
Its profile bitset encodes the first three two-bit marker loads,
with the fourth inferred from xor 1. Its 16 cut cap entries give
the clipped costs at outside pin zero; pin one is the complemented
mark mask. Full support is certified by positive singleton
pin-zero costs. Exact period pruning retains 1,884 canonical
four-mark rows, which expand via all 24 label permutations to
37,352 distinct labelled joint rows. This retaining of simultaneous
actual cap+color data is important: they are not independently
selected marginal or envelope values.

Fix the two-mark support {0,1}. The four-mark support can then be
2345, 0234 or 0123 according to overlap 0, 1 or 2. Use every labelled
joint four-arm state in each position and each of the exact
two-arm states. Try both actual fork palettes and use the exact
pinned cut recurrence. After periodic fork results are pruned,
there are respectively 112,056 / 88,440 / 4,877 live labelled seed
choices (actual width 32..378 / 28..254 / 22..63). These counts
are independently reproduced from the original four-mark input
file using literal marker and common-pin calculations.

## Exact singleton cost quotient

Full clipped cut data at a rooted twig are a function of the
label mask and the outside pin. At a fork, a given mask's two
outputs depend only on that mask's two pin entries from each
child, by minimizing over the fork's common side and paying
zero or one on its incoming stem. There is no interaction
between different masks. Thus we retain the exact 1024-point
profile and only the twelve entries from six singleton masks
and their complements. All discarded coordinates have no
effect on subsequent singleton values, with arbitrary mono
words or relabellings. This is a true recurrence quotient,
not a cut upper bound. Singleton.lean proves the exact
pointwise and arbitrary-path commuting properties without
axioms. The physical fork formulas remain exact for every
retained mask. We leave zero padding at discarded positions
in the binary representation.

This is also checked independently on the contained-(2,4)
predecessor's whole 102,809-state full-cut archive. For each
of the six mono append labels, recompute the full and preserved
cut transitions using the independent coordinate implementation,
and compare their singleton projections in the actual same labels.
All 616,854 append comparisons agree; the 102,809 archive rows
project to 49,550 distinct states, and their normalized images
are present in the new exact projected closure. The predecessor
contained archive's binary digest is pinned in replay. Its
source-only regeneration is included as a replay option.

## Width separator and joins

Take the two-sister fork as the left initial state and the far
cherry of the caterpillar arm as the right seed. Suppressing
any monochromatic cherry preserves both profile and cuts.
If the third arm were entirely mono at a new label, its stem
would separate that label by one edge. If entirely mono at an
existing label then six labels can only occur if the sisters'
support sets are disjoint; the sister not containing the
mono label would then be cut off by its single stem. Thus a
robust instance has a mixed right seed after suppression.
The left seed width is at most 2*3*63=378, and the right seed
width is 2.

At each separating shaft edge of a hypothetical no-flow
tree, the two exact normalized profiles are disjoint:
a common record literally lifts and cancels in each marker.
Their widths therefore sum to at most 1024. The finite
separator formalized in Separator.lean gives a balanced edge
with both widths at most 512, or an adjacent jump whose
left and right small halves become an overwide-left join
by appending one actual mono vertex. Only graft widths 513..1022
are necessary, as the right width is always at least 2.
A mono append preserves an injective copy of the exact
profile, so every prefix of a needed small rooted half
is also small. Hence whole arbitrary shaft lengths are
covered by a saturated width-capped finite-state closure.

After exact singleton projection the left basis has 7,424
canonical seeds. Its exact mono closure from them saturates
at 301,169 states. A separate literal coordinate checker
validates all transitions and independently regenerates
651,062 grafts from the small left states. Use the verified exact
206,628-state small right closure from All Caterpillars
archive SHA256
dece52ae35d88d63b1bb17e0f9e74adba9cb05c751b1d83d8e26046f8f1d11fe.

At each relative label permutation, require both external
pin sums for each singleton mark cut to be at least four —
necessary for the original robustness. Minimization over a
degree-two subdivision's common pin preserves the exact cut.
Then compare the entire marker profile, not singleton scalar
marginals. Pairs with summed width greater than 1024 meet
by pigeonhole. If a disjoint survives, the code reports
INCONCLUSIVE, since the other physical cuts were omitted;
it does not claim such a pair is robust. In the completed
scan there were no surviving disjoint pairs in either mode.
Exact totals are 117,451,651 balanced and 152,524,156 jump placements.
Checked counts are in EDGE.log and JUMP.log.

## Replay

Use little-endian C++20 and Lean 4.27:
`LEAN=/path/to/lean bash replay.sh CATERPILLARS-DIR CONTAINED-DIR four_mark_16digits.txt`.
Both old binaries can be regenerated from the corresponding
main source archives. Alternatively CATERPILLAR_DATA and
CONTAINED_DATA can supply them; checksums always apply.
CONTAINED-DIR is the prior Contained (2,4) main packet
SHA256 c75ffeb523196216d163681e4477df647ae948f4336f5c3a47f4e56cafe63971.
All new binaries are temporary. Use a unique TMPDIR with at
least 300 MiB space. Lean checks the local typed basis,
projection and separator, not the two complete C++ join scans
or the entire physical graph proof.
