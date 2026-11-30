# Six marks, one common edge: three/five against three/five

Let a trivalent tree have its leaves identified into six nonempty marks.
Require every nontrivial mark-separating cut to have size at least four.
Consider one tree edge such that each endpoint has proper exterior
supports of sizes (3,5) covering all six marks. All six label Steiner
subtrees contain this edge and their common intersection cannot continue
into any proper exterior arm. This is the one-edge G/G cell only,
not a theorem about arbitrary six-mark quotients or longer cores.

Fix the left three-support set to {0,1,2} and let its five-companion
omit 0. For the other five-support arm's omission y, its three-arm
contains y. The remaining symmetry freely permutes {1,2} and {3,4,5}.
There are 3 orbits for y=0, 4 for y=1, and 5 for y=3. Ordinary Lean
checks the 12 oriented representatives, their pairwise distinction,
and explicit witnesses for the endpoint-swap map. Eight are fixed by
swapping endpoints up to relabelling, while the other four are in
two pairs. The all-thin stage therefore uses exactly ten unoriented
representatives.

## Profile argument

Use the previous small and old-five catalogue proofs and their
arbitrary-depth rich reverse cover. If any genuine arm profile
is invariant under both directions of a pure label-pair period,
merge the marks, solve the five-mark quotient, and restore the loads.
If both five arms are H-rich, older line promotion proves a meeting.
H+V similarly promotes one side to a full vertical line and gives the
other side every high word. When omitted labels agree and both five
arms have V, choose nonstem B for each raw companion on the common
omitted mark and orient the old V lines in B and C directions. Both
endpoints have A at the common omitted mark and the complementary
even directions meet. Thus for the rich scan there is always one
finite no-H known arm; when missing labels agree it can be taken
genuinely thin. Orient that known arm to the right and check all
12 oriented geometries, so retaining only one unknown-side direction
does not drop any graph.

Fix A at the displayed stem. The two local orientations apply
L=(A B) to the small arm and R=(A C B) to the five-arm, or their
simultaneous B/C involution tau. Holding the left orientation fixed
and both right orientations suffices. For each pair of exact small
loads and one known right old-five load, form the right physical
total in six coordinates, XOR the left small load, and require zero
where the left five omits its label. The remaining coordinates
specify exactly one matched native left load; the last one is
determined by the stem. Apply old tau to these matched slots before
complementing. Sparse indexed adjacency contains exactly the
same points as the full table. An independent Python calculation
using all six coordinates verifies every color and cap calculation
on 3,072 fixtures across the 12 oriented geometries and both choices
of unknown side.

The paired cuts keep costs for both stem placements together.
The two placements of an omitted mark must be satisfied by the
same upper pair for the old-five cut. Upward caps and larger
no-meeting masks are conservative, and may create more candidates,
not discard a real tree. Exact role stabilizers of known profiles
are tested, raising all ties in the upper cuts; physical birth
labelling deduplication is independently audited on the full raw
catalogue.

For both five arms thin, use all 17,595 labelled five minima and
all six three-arm lower stencils on **each** end. Test the actual
298,615 labelled possible unknown thin profiles against necessary
mask and paired-cut fronts. For each surviving coarse root fully
restore the two independent actual three-arm owners and the known
five owner cohort. This tests 4,315,430,152 literal candidates;
263,629,795 are color-disjoint and none clears all paired cuts.

For rich arms there are 6,757 literal upper target masks, then 5,283
canonical starting masks and 6,583 reverse states. The terminal bitmap
covers 2,879,769,732 logical labelled birth proposals. Of 1,142 exact
colour containments, none fits either initial or advected paired cuts,
and no root requires restoration. A separate direct terminal check
recomputes 2,631 entire blocks of up to 64 births. In addition, the
literal fixture renderer compares complete sparse and normal dense
atom tables at all 3,072 physical fixtures before emitting them.
The entire raw profile cap-stabilizer test covers 71,459 transforms,
65,001 of them rich.

## Replay

The source-only replay begins with the two pinned products of the
earlier four- and five-root catalogue recipes. Build and run
`./replay.sh FIVE.txt FOUR.txt` with C++20, Python 3, and Lean 4.27.
The exact finite proof uses C++ replay and the upstream mathematical
classification. Ordinary Lean checks geometry and the local
bitmap/cap logic, not a kernel-elaborated theorem covering all
six-mark trees.
