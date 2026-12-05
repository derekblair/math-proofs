# Dirty repeated donors: a common essential donor and nested separating repeats

Use the third core of a simple cubic polyhedral projective-plane
map with no original cycles of lengths 4, 8, 16, 32, or 64. A P1
pentagon has four ordinary vertices and one first-round mark. A
marked block consists of all P1 faces at one such marked vertex
and has size one, two, or three. This packet gives two global
structural constraints even for dirty rings, and a controlled
case of discharging dirty blocks; it does not solve all P1s.

## Incidence and literal obstruction to automatic cleanliness

For size two or three, the union of the P1 faces in a marked block
is a disk. Along its boundary, the exterior face at a shared-edge
tip meets the block along the two boundary edges incident to that
tip: cubicity forces the same third face. Call this a double arc.
The other boundary edges are single arcs. In a size-two block
there are two double arcs and four single arcs; in a size-three
block there are three of each. An outside face can meet any given
P1 face on at most its one shared edge, by polyhedrality. A repeated
donor is an exterior face meeting two or more distinct arcs.
A size-two repeated donor must occupy two single arcs on different
P1s. In size three it must occupy two different single arcs,
all three single arcs, or one double and the opposite single on
the remaining third P1. In particular two occupied double arcs
of the same block are impossible: they share a P1.

Some pair of constituent P1s meeting a repeat donor F on separate
arcs gives a nonfacial dual triangle p,q,F. The two P1s meet by
their common marked-block edge, and their separate intersections
with F do not meet its endpoints as a triple common primal
vertex. Call such a triangle a repeat witness. In a size-three
block the shared marked vertex is incident only to the block,
so F cannot be there. In either size, choosing contacts on
separate arcs rules out a common ordinary tip. Its three primal
faces form a surface strip neighborhood of that dual triangle.
An essential witness has Möbius type; a contractible witness
separates and has annular type. With multiple possible witnesses
for a repeated donor, statements below apply to each witness.

Neither type is prohibited solely by local forbidden cycle tests.
The literal controls take a nine-vertex ordinary rim numbered
0 through 8 with three spokes from a hub mark to 0,3,6, making
three P1s. Another face F shares rim edges 1--2 and 4--5 with
two different P1s. Connect the four endpoints by two additional
paths disjoint internally from everything. For the annular strip
connect 1--5 and 2--4, of lengths 5 and 3. For the Möbius strip
connect 1--4 and 2--5, of lengths 4 and 12. In the first pairing
the two shared arcs have the same induced orientation from F
relative to the block, compatible with one orientation choice.
In the second they have opposite signs, so cannot both agree
after any flip; the glued union is nonorientable. In both cases
two disks are glued along two disjoint arcs, giving Euler
characteristic zero, hence the annulus or Möbius band respectively.
Expand the hub into its original triangle. The 18- and 26-vertex
subcubic open-port patches have respectively 47 and 50 simple
cycles, all literally enumerated and none of the forbidden lengths.
The face intersections at each of the specified bounded disks are
polyhedral. These are open-port countermodels to “all repeats
locally force a power”, not closed counterexamples.

## Essential repeats from distinct components share a donor

This assertion does not require P1 components themselves to be
single marked blocks. Suppose at least two distinct connected
components of the induced P1 dual graph each have an essential
repeat witness. The three-vertex essential dual curves must
intersect in the projective plane, hence share a vertex.
Their two P1 vertices lie in disjoint components. If their
donor were P1, it would belong to its corresponding component
by adjacency, and therefore it could not provide an intersection.
It follows that the donors equal a common non-P1 face F. Every
essential repeat in any of these components uses that same donor:
compare it to a witness from a different component. A repeat in
any further component must also use F.

Choose one witness from each of t such components. Its two P1
contacts occupy nonconsecutive neighbor positions along F, because
otherwise the witness would be facial at the shared corner.
Contacts from different components are likewise nonconsecutive,
since consecutive neighboring faces would be adjacent as P1s.
Thus 2t pairwise nonconsecutive edges of F are occupied and
d(F)>=4t. The corresponding link chords alternate pairwise
around F: two such essential triangles meet only at F, where
their mod-two intersection is one. Both endpoints of each
selected contact edge are ordinary (repeated-contact arcs lie
away from the shared mark of a size-two block; the boundary of
a size-three block is entirely ordinary).

For one P1 chosen from each of any s of the t components,
those faces are mutually disjoint. Their union with F is a disk
formed along s disjoint edges, so its boundary is simple. Each
adds three core edges and one first-round mark. Existing corner
route types on F are unchanged since the shared endpoints are
ordinary. If [L_F,U_F] is the interval of F's own boundary, the
union therefore gives [L_F+4s,U_F+5s] for every 0<=s<=t.
No such interval can contain a forbidden power. This is an
additional charge-independent bound on a common donor's vicinity.

## Contractible triangles trap residual pentagons

Apply the already proved A(clean)/B/P2--P9 payment with NO
payments to residual P0/P1. Consider any disk bounded by a
contractible nonfacial dual triangle. Among contained such
triangles choose an innermost one. Its interior vertices are
clean, since any triangle through an interior vertex is contained
in the disk and a contractible nonfacial one would yield a
smaller disk. All clean final charges except residual P0/P1
are nonpositive under the baseline tariff; each residual
pentagon has charge +1. The raw interior curvature sum equals
B0, the number of boundary-to-interior edges, by triangular
disk Euler. Every boundary vertex has at least one such edge:
on either side of an edge of the boundary its incident inside
triangle cannot have the third boundary vertex as its third
vertex, since then the boundary triangle would be facial.
Thus B0>=3. The three boundary vertices are dirty and cannot
receive the unit clean-A payment. All other outbound transfers
are at most one half per edge, so the final interior sum is
at least B0/2>=3/2. It contains at least two residual pentagons,
and hence so does the original disk.

Now assume no P0, and each P1 component is exactly one marked
block. For a contractible repeat witness p,q,F, at most one
further P1 inside can belong to its own component, since the
other two are on the boundary and F is not P1. By the preceding
bound there must be a P1 from a different component in the disk.
That entire component is inside: a P1 path cannot cross the
three-vertex boundary except through one of p,q, which belong
to a different component. Thus every separating repeat disk
strictly encloses another whole marked block.

In particular take an inclusion-minimal separating repeat disk,
if one exists. A strictly interior block cannot itself have a
repeated donor: its witness uses two interior vertices and a
third vertex inside or on the disk boundary (edges cannot cross).
All three witness edges are in the disk, with at most one boundary
vertex, so the witness triangle is contractible and its bounded
disk is strictly contained in the original. That would contradict
minimality. Hence an innermost separating repeat disk contains
a different block with no repeat donor at all. This conclusion
does not assert that its rim faces have no extra adjacencies.

## A controlled common-donor closure

Assume again no P0, each P1 component a single marked block.
Some blocks may be paid by the already proved isolated-clean or
annular subclasses, with their own hypotheses. Suppose all other
P1s are adjacent to a common donor F, and among the fully F-paid
blocks at least three have an essential repeat witness through F.
Pay every one of these remaining P1s one unit from F, along
their shared edge. Keep the existing tariff elsewhere and continue
to pay only clean A initially.

The capacity at F follows from forced gaps, with no large-degree
threshold. A run of consecutive paid slots around F cannot
include P1s of different blocks. The only way to go from a P1
to another paid type is to an A across 00, but A can have at
most one such P1 neighbor within the run: at its interface to F,
only one of its two neighboring edges on A is 00. Its other
side can only lead out to P2/P5 (across 01); those types, if
paid through their authorized interface, cannot extend this path
further, as in the baseline tariff. Thus a paid run cannot
connect two nonconsecutive groups of P1 slots through other
types. Nor does F have three consecutive P1 slots of one
block: in size two there are only two faces, and in size three
three consecutive P1 contacts would occupy two double arcs,
which share a constituent and violate polyhedrality.
Each chosen essential witness therefore contributes two separate
paid runs, with no sharing between its block and another.
With at least three witnesses in distinct blocks, at least six
different empty gap slots are required around F. Every paid
slot costs at most one (including old solved-block payments),
so F's total is at most d(F)-6. Outside F the same old donor
arguments apply; this payment changes none of their requests.
As an alternative, without counting witnesses, any donor F of
degree >=30 can pay all its incident unsolved P1s: any run with
P1 consists of a consecutive singleton or pair of P1s, at most
one A on each side, and at most one additional half-cost P2/P5
on either side. Including one gap, the maximum ratio is 4/5
(two P1 plus two A), so <=4d/5<=d-6.

The innermost-disk essentiality argument still works with the
new unit P1 payments. Equality of outbound boundary loss with
raw interior curvature would require a unit leaving at every
boundary-to-interior edge. No boundary vertex can receive a
clean-A tariff, hence all three boundary vertices must be P1.
But then they are in the same marked block, and the three-face
triangle is facial at its shared primal mark, a contradiction.
Therefore no contractible nonfacial triangle remains. Use the
existing essential-chord selection to pay every dirty A as well.
No charge is positive, contrary to projective Euler total +6.
This proves only the stated common-donor subclass.

The literal controlled checks replay with python3 repeat_patch.py.
