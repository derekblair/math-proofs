# Seven fixed matching colors: support reduction and identical-six-cycle exclusion

Consider a fixed-point-free local involution on a derived K12
one-factorization of an order-12 elation semibiplane that fixes exactly
seven of its eleven matching colors. There are two moved color pairs.
This packet excludes the subclass in which both moved pairs project
onto the same six-cycle, and independently reduces the general f=7
support possibilities. No other surviving support shape or order-12
plane result is asserted.

## Two projected supports and the affine rank reduction

Collapse the six vertex transposition pairs. A moved color cannot
contain a transposition edge (which would also lie in its conjugate)
or use both physical edges of one alignment between two blocks (again
shared with its conjugate). The latter rules out any repeated block
edge in its projection, since each of the two blocks must use both
of its vertices. Thus each projected moved pair is a simple spanning
2-factor, either a six-cycle or two triangles. For each support edge the two conjugate colors jointly consume both
physical edges of one of the two alignments. If both supports use an edge, their
alignments must be complementary there.

For an oriented component, let t(v) be the endpoint bit used by a
chosen moved color on the outgoing edge. The incoming edge uses the
other endpoint. On v→w the alignment is t(v)+t(w)+1 over F2, so the
XOR around that component equals its length modulo two. These
constraints suffice to reconstruct t from one freely chosen starting
bit per component. Since a pair of moved colors is unordered, flipping
all component starts in a moved pair only exchanges its two labels.
A disjoint-triangle support therefore carries one explicit relative
phase. Neither pair can share a triangle with the other: all three
common alignments would have to be complementary, reversing the
required odd XOR on that same triangle. In particular the identical
two-triangle support pair is impossible.

There are 15 first-occurrence alignment bits, five cut gauges, and
c_A+c_B−2 relative phase bits, where c_A,c_B are the numbers of
components in the support pair. Choose one support as first on each
shared edge; its complement gives the second. In a dependence among
the cycle parity equations, the union of the selected cycles of one
support must equal the corresponding union in the other. For distinct
supports this could only happen via a common triangle or two equal
full supports, both excluded. Therefore the parity rank is c_A+c_B,
and the normalized dimension is exactly eight, or 256 states before
duplicate invariant-color or remaining support/block permutations.
The five cut gauges are independent on a star of K6. A gauge fixing
all moved alignment bits flips a constant bit on every component of
the union; that union is connected in every feasible support shape
(a six-cycle is connected, and two distinct two-triangle partitions
cannot have the same two components). Hence the cut quotient loses
no untracked relative phase. Equal six-cycles instead give one
consistent parity equation, since all six complementations preserve
its even XOR; this gives 512 star-normalized states before
exchanging the two unordered moved pairs and duplicate colors.

`supports.py` generates all 70 labeled supports both by six-edge
subsets and independently by permutation of a literal exemplar of each
shape. It partitions the 2,485 unordered support pairs into 15 exact
S6 orbits. One is the inconsistent identical two-triangle pair; the
remaining 14 comprise ten six-cycle/six-cycle, three mixed, and one
distinct two-triangle pair. For every orbit it cross-checks Gaussian
rank/consistency against the complete literal star-word count.
These are support and alignment constraints, not rooted exclusions of
the other 13 feasible shapes.

## Complete identical-six-cycle census

Fix the common projected six-cycle. Its six edges are saturated by
the moved pair orbits, and each other edge has residual multiplicity
two. Each invariant color either uses a transposition in a block or
pairs two blocks equivariantly. The positive loop sizes partition six
with even parts, giving profiles (6), (4,2), and (2,2,2). For each
loop-bearing color choose a perfect matching of its remaining blocks;
the other invariant colors are loop-free. The two skeleton generators
use respectively a residual edge recursion and direct enumeration
of the multiplicities of the four possible loop-free matchings in
the complement of the cycle. They give 1, 2, and 7 skeletons,
respectively, up to the dihedral support stabilizer.

Complementing all six moved support bits exchanges the two moved
orbits. Each lifted skeleton also has a toggle for any repeated
invariant color, supported on its cross-block matching. This is
disjoint from the common cycle. The exact quotient is by star
gauges, moved-orbit exchange, and repeated-color exchange; both
gauges verify the relevant span has full rank on all ten skeletons.
The primary abstract action transports the first-occurrence bits
and complementary alignment conventions. The independent verifier
uses a different star root: it expands the actual twelve-point
matchings, physically permutes every endpoint, extracts all four
moved colors again, and compares exact physical orbits. An orbit
with nontrivial induced block stabilizer lifts to an automorphism
other than the marked common flip, ruled out by the preceding
local bound |Aut|<=2. This leaves 0, 34, and 204 free candidates
for the three loop profiles. `literal.py` independently checks each
row is a complete K12 factorization, has precisely seven fixed
colors and four moved, and has the required identical moved
supports and correct loop populations.

## Rooted exclusion and limits

Use the unsigned elation semibiplane model of
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
Root-neighbor columns are K12 vertices; outside-class rows are
their pairs; the other row classes are matching colors. At each
deleted vertex, five rainbow 2-factors partition the remaining
K11. Two such partitions in distinct classes must have overlap
tables with every row and column permuting (1,2,2,2), according to
equality of their root anchors. Dropping the actual anchor names
is a relaxation, so an empty exact join suffices to reject.

The primary and alternate independently enumerate rainbow factors
and their exact edge covers, use opposite deleted-vertex orders,
and independently reject every one of the 238 free representatives.
Primary: two exact empty domains, 236 exact zero-pair joins.
Alternate: seven exact empty domains, 231 exact zero-pair joins.
There are no fallbacks and no residual. Translating partner domains
in the primary uses invariance of the factorization under the
local flip, not any extension of that flip to the plane.

Run `sh replay.sh` with Python 3 and C++17. No new Lean, priority,
full f=7 elimination, or order-12 existence claim is made.
