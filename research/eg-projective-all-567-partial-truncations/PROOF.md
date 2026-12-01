# All partial triangle truncations of projective 5/6/7 cubic cores

**Theorem.** Let G be a finite, simple, connected, cubic
graph polyhedrally and cellularly embedded in the projective
plane. Suppose its faces have sizes five, six or seven.
Choose **any** subset of its vertices, independently replacing
each chosen vertex by a triangle with three distinct
attachment vertices for its original incident edges.
The resulting graph contains a simple cycle of length
**8, 16, or 32**.

No bound is imposed on order, edge-width, or the number
or adjacency of marked vertices, pentagons or heptagons.
This closes this specified infinite family, **not** the
unrestricted Erdős–Gyárfás conjecture. The proof is exact
computer-assisted, with written geometric steps rather
than a Lean formalization. For comparison,
[Culus](https://arxiv.org/abs/2610.26403) treats cubic
projective embeddings with arbitrary face sizes at
face-width at least 3 and edge-width at least 48 and
guarantees a power-of-two cycle of length 4 through 128.
The hypotheses here instead restrict face sizes of the
pre-truncation core, with no width restriction. No
priority claim is made.

## Reduce to a marked pentagon triple

Assume none of 8,16,32 occurs. The preceding verified
reduction is in [the preceding packet](../eg-projective-reduce-to-pentagon-triple-marks/PROOF.md) and
`Peter-EG-RP2-Partial-Truncations-No-Pentagon-Triple-Marks.tar.gz`,
SHA-256
`ad5aef1d325a57ce0362d0873dac306a5784ba07f0e464066b55cf2105a0a3b4`.
It proves the following facts in this avoidance regime:
the only face types are P0 (unmarked pentagon), P1
(pentagon with one mark), H0 (unmarked hexagon), and B0
(unmarked heptagon). Every mark lies on three P1.
If no vertex is marked at all, the unmarked 5/6/7 theorem
pinned in that chain already gives an 8- or 16-cycle.
It remains to rule out a single mark at a triple of P1
in an otherwise entirely arbitrary core of those types.
The companion packet contains exact checks for its own
reductions; this packet checks the final triple case.

Fix the triple of P1 faces a,b,c incident to a mark.
The corresponding dual triangle abc is an actual
face of the simplicial dual, since the three primal
faces meet at that marked cubic vertex. Each pair
ab,bc,ca shares one edge with this marked endpoint.
The other endpoint is unmarked (each P1 has just
one mark). Let A,B,C be the third faces at these
three opposite endpoints, respectively. They are
exterior to the triple and pairwise distinct: at
each P1 the two endpoint thirds occupy different
positions in its simple five-cycle link. For
example the order of outer neighbors around a
is (A,M_a,C); the other two neighbors are b,c
and lie at the marked corner. These exterior lists
for b,c are (B,M_b,A) and (C,M_c,B). Each contains
three different vertices, but they may identify
across lists. Thus the three unknown M faces are
each either the allowed opposite one of A,B,C, or
one of up to three additional faces. No exterior
is one of a,b,c, which are already the two other
marked-corner neighbors of each pentagon.

Let S be the subgraph induced by a,b,c and all
exterior faces, on at most nine vertices. Thus
all edges from a,b,c are known. Each exterior
path of three in those lists has its two
consecutive edges. We know as **actual facial
triangles** of the full dual:
* abc, at the marked core vertex;
* abA, bcB, caC, at the opposite endpoints;
* for each of a,b,c, that P1 together with
  each pair of consecutive neighbors in its
  exterior three-term list (one triangle for
  each such pair).
The latter two sets are all at unmarked core
vertices. These observations use only the
three distinct facial sectors at a cubic
vertex, and no extra assumption about which
other dual triangles are facial. We enumerate
all unspecified induced adjacencies just
among exterior vertices.

## The exact local model

Every selected exterior face is one of the four
types P0,P1,H0,B0. Its full degree is respectively
5,5,6,7, at least its degree inside S. Adjacent
P0 are impossible (their two unmarked disks
give an 8-cycle). An embedded simple connected
projective graph S has at most 3|V(S)|−3 edges:
its spherical lift is simple, and the bound
follows by the planar edge bound for the
connected lift. If the lift disconnects, each
sheet is a separate planar copy of S, which
has the stronger planar bound.
All these are necessary filters only.

Each exterior P1 has one mark. Partition these
P1 by whether they carry the same actual core
mark. A group is a clique in S of size at most
three, because two faces at one cubic vertex
are adjacent and there are at most three.
It cannot be the a,b,c group: all three facial
sectors of that mark are already occupied.
If a group has fewer than three selected faces,
the missing faces are P1 outside S (all marks
occur on three P1 by the companion reduction)
and must neighbor each chosen face in that group.
Therefore each such selected P1 needs at least
3−group size unused degrees outside S. We do not
assume that every candidate group assignment
extends to a full graph. All of them must be
excluded.

For any selected subpatch with a single simple
boundary, its length and number m of boundary
marks are computable:
* length is the sum of selected face degrees
  minus twice the number of induced shared
  edges among those faces;
* a mark group contributes exactly one to m
  if one or two of its faces are in the
  subpatch, and zero if none or all three
  are. Indeed a point incident to all three
  selected sectors is interior, and one
  incident to one or two is on the simple
  boundary. A group with missing members
  outside S cannot contribute all three.

The mark formula includes the group on a,b,c and
does not depend on unknowable exterior locations
of partially visible marks. A simple core cycle
of length d and m marks lifts to every length
from d+m through d+2m: choose a one-edge or two-
edge path independently between its two ports
on each replacement triangle. These lifts stay
simple. So a verified single-boundary patch whose
interval contains 8,16,32 is a sufficient witness.

## Sound single-boundary patch tests

The checker uses only the following two sufficient
tests. It does not require a characterization of
all possible witnesses.

**Disk constructions.** A single primal face is a
disk. Suppose a selected set has already been certified
as a disk, and consider adding primal face F. Let U
index its selected neighbors, one per shared edge.
If U is a singleton, the overlap is exactly one shared
edge by polyhedrality and cubicity. If U has more than
one vertex, form an overlap graph on U: join two
neighbors x,y only when the dual triangle Fxy is
one of the known **actual facial triangles** listed
above. Such a joining certifies that the two overlap
edges share a primal endpoint, where the three
corresponding facial sectors occur. In the disk
already built that endpoint is on its boundary
(the sector of F is missing), and those overlap
edges are consecutive along that boundary. If the
overlap graph is a connected path through all of
U, the entire overlap is therefore one consecutive
edge path on both disk boundaries. It is proper
because the path graph, not a cycle, was required.
All actual intersections of F with the previous
disk are covered by these shared edges: at a cubic
primal vertex any pair of incident faces also shares
an edge. An unrecorded joining between the two ends
could only close the path into the entire boundary of
F. The computation rejects all overlaps of five or
more edges, because every full face degree is at least
five, so such a closure is excluded.
In all cases, overlap is a proper simple path
so attaching F gives a disk, with no extra isolated
point intersections. This dynamic test requires an
actual facial witness for each joining, never just
adjacency of the two neighboring faces.

**Induced unicyclic constructions.** A selected
connected induced subgraph whose unique cycle
has length three or four consists of that cycle
plus branches. A short dual cycle with boundary
degree sum below 18 (length three) or below 22
(induced length four) cannot be contractible
nonfacial:
after lifting to the sphere, each disk side of
a nonfacial triangle has at least three interior
vertices by degree at least five. Euler counts
(3m-S) interior-only edges for m interior
vertices and S attachments to the boundary.
The planar bound imposes S>=6 on each side,
requiring boundary degree sum at least 18.
For an induced four-cycle, a side cannot have
zero interior vertices without a chord, or one
without an interior degree at most four. With
two, both need degree five and hence eight
attachments and one interior edge, contradicting
(E_{int}+S=3m+1=7) by disk Euler. Thus
there are at least three interior vertices and
the planar edge bound gives S>=7 on each side;
the degree-sum threshold is 22.

A qualifying triangle is therefore facial or
essential; a qualifying induced four-cycle
is essential, **not** assumed facial. For a
facial triangle the three primal disks give
a disk. For an essential cycle, the selected
primal disks glue into a band along their
cycle of shared edges. Two gluing edges in
one selected disk cannot meet at a vertex:
the other two cyclic neighbors would then
be adjacent by cubicity, yielding a chord
for a four-cycle, or making the dual triangle
facial for a three-cycle. Polyhedrality and
cubicity give no further intersections.
The band has the essential dual cycle as
core, hence is Möbius on the projective plane
and has one simple boundary. Add any branches
one face at a time, each gluing along its
sole shared edge (induced unicyclic shape).
This preserves one simple boundary, whether
disk or Möbius. No test assumes the facial
status of an unknown cycle.

## Exhaustive final obstruction

The exact checker generates the exterior
aliases, admissible edge sets, four-way
face types and exterior mark partition.
It also performs one geometric degree
prune for a saturated S: if |E|=3|V|−3,
the given embedding has triangular disk
faces, by lifting to the sphere to obtain
maximum planar size. The lift is connected
(otherwise a sheet violates the planar
bound), faces are paired by the free
deck action, and each triangular face
projects injectively because identifying
two vertices would project an edge loop.
Any added vertex in a triangular disk
region requires a neighbor inside the
region at every one of its three
boundary vertices. Therefore if only one
or two vertices of S have any degree
deficit, refinement is impossible. If
exactly three have deficit one each,
the only candidate region would have
those three vertices as boundary; each
would have a unique interior neighbor.
They must all have the same interior
neighbor (look at the facial third
of each boundary edge), and the three
fan triangles give it degree three,
impossible in a dual with minimum
degree five. These are safe prunes
because S is induced.

The exact ledger counts 625 graph
patterns, 610153 type colorings after
local degree/P0 filters, and 171044
eligible group patterns after both
the saturated degree prune and
missing-group-degree checks.
Just eight patterns survive the
simple-boundary interval tests.
The checker directly verifies that
all eight are K6; it does not assume
that the types or alias pattern
force K6 when no patch fires.

In each such K6 the three P1 vertices
a,b,c already have their full degree
five. The embedding is saturated and
all its regions triangular as above.
An extra vertex could be inserted
only in the region with boundary
the complementary triple A,B,C,
if that were facial. But two
complementary triangles cannot both
be faces of a K6 triangulation of
the projective plane. There are
ten triangular faces in total.
If abc and ABC were both faces,
the eight other faces would be
mixed, each consuming one edge
incidence within one of those
two triples. The six within-part
edges have only one remaining
incidence each after abc,ABC,
insufficient for eight faces.
Here abc is facial, so ABC is
not. Thus K6 admits no refinement
compatible with the saturated
pentagons. Seven survivors
have an exterior H0 or B0 with
degree above five, immediately
impossible. The last has all
six faces P1 with the exterior
three in the same mark group,
which would make ABC facial
and is again impossible.

No marked triple can occur
under avoidance. The earlier
reductions then show no marks,
and the unmarked theorem
finishes.

## Replay

Run `bash check.sh` to compile
and run the exact C++17 checker.
It confirms the ledger and the
form of all survivors; the
K6 completion impossibility
is the written argument above.
The computation uses no graph
census, solver or unverified
third-party code. Geometric
arguments are written and
not Lean-verified.
