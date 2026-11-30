# Signed partition profile for exact marked-tree 4-flow

This is an alternate exact state representation for both binary
coordinates, based on the one-bit connected-boundary profiles in the
adjacent matching packet. It is not a new universal existence theorem.

Fix a subset of selected tree edges giving every internal vertex
degree exactly two. Its complement is the B matching; alternate A/C
on each selected path. After identifying equal marks, completed paths
give a mark endpoint multigraph Q. At total zero selected parity,
the initial high defect of each Q-component is the number of its
B leaves plus its even-length A/C paths, modulo two. The number of
even-length paths modulo two is also the parity of all internal
vertices of those paths: a path with edge length d has d−1 internal
vertices. The B-leaf term at full even selected parity is simply
the total number of original leaves of the marks in that component.
Equivalently the resulting whole-component defect is the parity of
the B edges crossing its full physical shore: sum degrees of the
B matching on all its internal vertices and original leaf ports.

Alternating-color reversal on a path toggles the other bit at both
endpoint marks and affects no other leaf. Therefore actual full
zero flow exists for this choice exactly when each Q-component has
zero high defect. Connectivity is sufficient, but it is not required.

## The weighted rooted state

For each rooted branch keep the stem-selected bit, selected
mark-parity vector, and the open mark if there is a selected stem.
The remaining state is a partition of all mark labels plus one
weight bit for each block, representing the sum of the parities of
actual internal path vertices assigned to that block. On an open
path assign its current internal vertices to its known leaf mark.
Unused marks are separate zero-weight blocks. Summing two states
means union of partition equivalences and xor of all previous
weights sent to each merged block.

At a selected-stem fork exactly one child stem is selected; add the
new internal vertex's bit to its surviving open block. At an
unselected-stem fork both child stems are selected: first join the
two open-mark blocks and then add the new internal vertex's bit
there. A literal leaf has no internal weight. When gluing two halves
require equal stem choices, join their open blocks if selected and
do not add any physical vertex. The result is feasible exactly when
total selected parity is zero and every final block's stored weight
equals the xor of its known total leaf parity bits.

Every recorded state represents a physical selected edge pattern,
by induction, and every physical selected degree-two pattern is
represented. This gives exact full-flow feasibility. One can recover
a coloring by recording the choices, alternating each selected path
and solving the even-incidence correction in Q by paths between
pairs of odd defective marks.

## Safe dominance and verification

For the same stem, selected parity and open mark, a coarser
partition with compatible weights dominates a finer one. Here
compatibility means its weight vector is the blockwise xor
pushforward of the finer vector. Every future partition join and
new internal-vertex contribution respects this pushforward. If every
final fine block has zero defect, a coarser output with the induced
block weights also has zero defect. Dominance preserves existence,
not count or the entire family of witnesses.

A separate seeded control checks the plain and dominated algorithms
against direct literal ternary flow enumeration on 1,188 trees with
up to six marks and twelve leaves, including 674 negative results.
This does not establish a performance speedup over exact fixed-mark
flux tables or resolve the arbitrary six-mark conjecture.
