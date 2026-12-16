# A finite obstruction to the one-deleted-leaf 4-flow route

There is a 42-vertex simple bridgeless cubic graph G with a prescribed
2-regular subgraph S of lengths 6,6,6,4 such that H=G−E(S) is a spanning
tree. It has a literal prescribed CDC with 21 simple circuits. But
neither the quotient G/E(S) nor that quotient after deleting **any one
of the 22 H-leaf edges** admits a nowhere-zero 4-flow. Consequently
every choice of deleted leaf, quotient flow and palette gauge in the
one-deleted-leaf chord method fails on this instance before its
cycle-membership test. This is only a falsifier for that **unreduced
proof method**, not for the prescribed-CDC conjecture. In particular
the example includes same-prescribed-cycle cherries and reducible
cyclic 3-cuts. It is not an answer to the snark [Problem 5.1 of
Hoffmann-Ostenhof, Zhang and Zhang](https://doi.org/10.1016/j.ejc.2019.06.006).

## Projection proving all leaf deletions fail

Start with the Petersen graph on its outer pentagon and inner star.
Its three independent vertices 0,2,8 leave a connected seven-vertex
tree. Turn each incident port into a separate leaf and join the
three leaves of each removed vertex into a prescribed triangle.
The three prescribed triangle contractions recover Petersen.

At each of the nine original leaves replace that vertex by a
triangle containing two new leaves of the same prescribed cycle
(their connecting edge is part of the prescription). Its third
vertex is an internal parent attached to the unchanged old stem.
This replaces three triangles by three hexagons. In the quotient,
each such parent has one stem and two parallel edges to its marked
vertex. A binary two-coordinate flow on the quotient therefore
assigns the stem the xor of those two port values. If one physical
leaf edge is absent, treat its color as zero in this expression.
The old stem has not been deleted, so its color remains nonzero.
Substitute each stem for its original Petersen edge. At each marked
vertex conservation still holds because every pair of port values
has been replaced by its xor. Unmarked conservation is unchanged.
That would be a nowhere-zero 4-flow on Petersen, impossible.

Add the fourth prescribed square by replacing one of the shield
leaf attachments by a caterpillar retaining the old leaf at the
far end and carrying four new leaves. In the quotient the internal
caterpillar plus its new marked square has a two-edge interface:
one stem to the old parent and one attachment to the old marked
hexagon. Conservation across that interface forces identical values.
If the retained old leaf edge rather than an inner branch edge was
deleted, that interface becomes a singleton and its stem is forced
zero, already impossible. Otherwise identify the two interface
values and use the previous Petersen projection. A deletion
outside this caterpillar does not affect the two-edge argument.
Thus every eligible deletion fails, independent of gauge.

## Literal positive cover

The nine triangle expansions are explicit local operations on any
prescribed CDC of the seed. The three unordered turns of a cubic
vertex each occur exactly once in a CDC, by solving the three
pair-sum equations with every edge covered twice. Replace each turn
by the direct physical edge between its two exterior port vertices,
then insert the new triangle as another cover member. The old
prescribed cycle passes through the two actual S ports and is
lengthened as required. No lifted circuit can repeat a new vertex,
since it visited the old vertex at most once.

For the fourth square, take a cube with square faces
g0–g1–g2–g3 and b0–b1–b2–b3 and the four matching spokes.
Open the edge g3–g0. Of the six square faces, the two formerly
using that edge leave paths g3–g2–g1–g0 and g3–b3–b0–g0. The old
leaf-to-parent stem has two cover occurrences. Replace each by
one of these paths, preceded by the retained leaf to g3 and
followed by g0 to its old parent. Keep all four other cube faces,
including the newly prescribed b-square. The old prescribed
hexagon at the retained leaf is untouched. Because each old
circuit uses its stem at most once, and new vertices are fresh,
all cycles remain simple.

`shield.py` constructs the small seed by its finite signed contour,
executes these explicit surgeries and emits the literal graph and
CDC. `shield_verify.py` independently checks the literal graph has
42 vertices, 63 physical edges, no bridge, a spanning tree outside S
and exact prescribed circuit coverage. Its independent exact bottom-up
XOR DP proves absence of a binary two-coordinate nowhere-zero flow
for the intact quotient and each of 22 deletions. It tracks attainable
xor values on three marked blocks (the fourth is forced by global
conservation), with three possible incoming colors per tree node.
There is no heuristic cutoff. Ordinary Lean independently checks
cubic degrees, physical edge simplicity and multiplicities, and the
21 literal circuits including all prescriptions.

## Why the chord condition itself is sound

Let a deleted H-leaf edge be uw, with u belonging to S. If the
contracted deletion admits a binary two-coordinate nowhere-zero flow
q, integrate it around each S circuit to color its edges in the
four-element palette. Its per-cycle start color is arbitrary.
An S edge has the extra prescribed label and its four-palette
color. The two neighboring S edges at u get the same color x.

A surviving leaf sends demand
bit(color before) XOR bit(color after) in the even-weight subspace of
the four-bit palette-mask space. A reduced-tree edge label pair is
the XOR of leaf demands on either side (the total is zero). The
linear map bit(a) to a in the binary two-coordinate space sends
that mask to q(edge), which is nonzero. Of the even four-bit masks,
the empty and full masks both map to zero, so the mask is a pair.
At each tree vertex the incident masks xor to zero; each color
then has degree zero or two by subcubic degree. At u the surviving
color x has degree two. This describes the unique tree lift of
the fixed integrated color assignment. If u and w are on the
same simple x-circuit, the two u–w arcs of that circuit closed
with uw replace it, cover uw twice and preserve every prescribed
member. Mere equality of colors on distinct components is not
enough. This repeats the known existence ingredient with an
explicit tree formula; the universal negative example above is
a method limitation, not a new theorem about 5-CDC characterization.

## Replay

    (cd .. && sha256sum -c SHA256SUMS)
    python3 shield.py
    python3 shield_verify.py
    lake env lean ShieldedChord.lean
