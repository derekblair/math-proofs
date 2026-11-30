# Robust six marks with a contained pair and a four-mark sister

Let a physical cubic tree have six marks and minimum marked cut at
least four. Suppose a junction sees one rooted arm on exactly two
marks, a second rooted arm on exactly four marks containing those
two, and a third arm consisting of a rooted cherry followed by an
arbitrary path of mono side twigs. Then the tree admits a proper
nonzero Klein-four edge coloring with all marked loads zero.
This is the contained-overlap case of the (2,4) sister-support
geometry. It is not a theorem for other (2,4) overlaps or for all
three-cherry trees. The two first arms have arbitrary literal shapes.

## Exact input data

Normalize each rooted stem to 1, retain all attainable marker XOR
loads, and pin each clipped marked cut at the outside of its stem.
The 3-state full-two basis is exact and formalized at arbitrary
depth in PairBasis.lean. If any literal twig has an actual pure
pair period (both independent hue translations along its two
labels), merge those labels, apply the prior robust-five theorem,
and restore the arbitrary two split loads using the period at the
actual stem hue. The five-mark cuts are original cuts, and the
orientation inside the twig preserves all other loads. Thus a
hypothetical no-flow instance has no literal pure-period twig.

The four-mark input is the pinned exact earlier ordinary
profile+cut table four_mark_16digits.txt, SHA256
92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7.
It stores the first three 2-bit loads (fourth inferred from total
1) and all sixteen paired cap values (pin one is the complemented
mask). Positive singleton cap entries identify full support.
Filter actual periodic profiles; the 1,884 K-free four-support
canonical rows expand to 37,352 distinct exact labelled joint
rows, including all 24 possible four-label permutations. A
separate C++ decoder of the pinned file computes the same
labelled profile-and-cut collection directly in six coordinates.

For containment, fix the lower arm labels 0,1 and the upper arm
labels 0,1,2,3. All relative assignments lift to this geometry
by relabelling, with the exact basis and 24 permutations of the
four-mark values covering all colour and cap relationships. Fork the
two literal arms in either permitted palette order with full cut
min-plus updates. Exactly 4,877 labelled seed pairs are K-free,
yielding 582 canonical joint seed states. Their widths range
22..63. A weaker analytic upper bound is 2*3*63=378, hence every
seed is small enough for the established width separator.

## Complete literal shaft closure

At either end a mono twig can be replaced by a mono leaf with
identical exact normalized profile and all pinned cuts. In a robust
six-mark input the end cherry of the third arm can be taken mixed
by iterating that suppression: otherwise the third arm would
use only one mark, and the first two together use only four,
incompatible with six overall.

At each separating edge of a hypothetical exception the left and
right normalized profiles are disjoint (a common exact marker-load
record cancels at every mark when the hues on the shared stem are
both chosen as 1). Both widths therefore sum to at most 1024. Starting
from the 582 states on the left, append mono forks of any of the
six marks to reach the right mixed cherry. Actual width never
decreases under a mono append: each permitted palette order
injectively transports every old load. The finite width separator,
proved in Separator.lean, reduces to a balanced edge (both widths
≤512) or an adjacent jump (a mono graft crosses width 512 on
the left, and the right is still small). No upper bound on physical
length is used. For the jump it suffices to check graft widths
513..1022, since the right holds at least the two mixed-cherry
load records and a larger left intersects by pigeonhole.

The exact left profile and full capped cut recurrence over all
six mono labels saturates at 102,809 small states. An independent
coordinate implementation validates all closure successors and
constructs the 229,594 exact grafts afresh. For the right side use the exact
206,628-state closure from All Caterpillars, archive SHA256
dece52ae35d88d63b1bb17e0f9e74adba9cb05c751b1d83d8e26046f8f1d11fe.
Its binary data and both new left data digests are pinned.

## Exact joins and replay

Try every relative label permutation. Robustness requires that
for each singleton mark cut both sums of corresponding outside
pin costs at the joining stem be at least four. Optimizing a common
pin on an artificial degree-two subdivision preserves the real
cut. The checker uses these necessary singleton cut gates and then
intersects the full exact load profiles, with no relaxation to
projected scalar colour compatibility. No disjoint profile pair
survives either join. There are 78,571,175 balanced and 111,513,130 jump group placements.
Full exact checked counts are in EDGE.log and
JUMP.log. This is not a whole six-mark computation in Lean; the
listed local inductions and separator are formally checked.

Replay with little-endian C++20 and Lean 4.27:
`LEAN=/path/to/lean bash replay.sh PREDECESSOR-DIRECTORY four_mark_16digits.txt`.
PREDECESSOR-DIRECTORY is the extracted All Caterpillars archive;
CATERPILLAR_DATA may instead preload that exact regenerated binary.
Use an isolated TMPDIR with at least 150 MiB free.
