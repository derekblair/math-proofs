# The shared-pentagon residual for arbitrary projective partial truncations

Let G be a finite simple connected cubic core, polyhedrally
and cellularly embedded in the projective plane with face sizes
five, six or seven. Mark any subset of core vertices and replace
each mark by a triangle with three distinct attachments for its
original incident edges. We study absence of simple cycles of
length 8, 16, and 32 in the resulting graph.

**Unbounded closed case.** Suppose the pentagon adjacency graph
has no triangle and no mark lies on a heptagon. Then the
truncated graph has a simple cycle of length 8, 16 or 32.
The marks may lie on two pentagons simultaneously, and no
restriction is made on heptagon adjacency, core order, or
edge-width. The case of arbitrary marks on general pentagon
configurations is not closed here.

**General necessary reduction.** Under avoidance, only the
six palette states (P_0,P_1,H_0,H_3,B_0,B_2) occur.
Every mark is independent of the other marks and occurs on
at least two pentagons. Every H3 has six distinct P1 neighbors,
and every B2 has four distinct P1 neighbors and all remaining
neighbors in P0,P1,H0. If t counts marked vertices on three
pentagons, then
```
p1 = 6 h3 + 4 b2 + 3 t,
q  = 3 h3 + 2 b2 + t,
p0 = 6 + b0 − 6 h3 − 3 b2 − 3 t.
```
Here p_i,h_i,b_i denote face counts and q is the number of
marks. In particular (q\le(6+R)/2), where (R=b0+b2)
is the total heptagon count.

The lift interval and initial exact face-edge palette are
in the no-pentagon-mark companion archive
`Peter-EG-RP2-Partial-Truncations-No-Pentagon-Marks.tar.gz`,
SHA-256
`266104671906977cb1970a2ef365a1f43b51730791cf546229c370076ef4fb51`.
We use two local results from it valid wherever the specified
neighbors are present: an H3 with six B4 neighbors is
impossible (chain patch and saturated ring); a B2 with all
four mixed edges adjoining B4 is impossible (mixed collar
and K5 patch). These local exclusions do not require that
marks avoid pentagons elsewhere. The P5 exclusion is in
`Peter-EG-RP2-Partial-Truncations-Isolated-Pentagons.tar.gz`,
SHA-256
`01cb1f81098c3814ca19ce18b8b60ab6fba41698f89a7160d85495be4d388ab8`;
that local lemma also holds irrespective of other pentagon
marks. The zero-mark case is the unmarked 5/6/7 theorem pinned
in the first companion. This is a restricted extension, not
the unrestricted Erdős–Gyárfás conjecture.

## Local geometry

A simple core cycle of length d with m marks has a simple
lift of each length from d+m to d+2m. The three distinct
facial sectors at a cubic vertex are pairwise adjacent.
The faces are distinct because their boundaries are simple;
all neighbors along a face are distinct by dual simplicity.

Three induced dual path vertices correspond to three face
disks glued consecutively along one edge, with no other
intersections. Their simple boundary has length equal to
the sum of sizes minus four. Its mark count is the sum
of incidences minus the marked endpoints along those two
edges. More generally a disk patch length is the selected
degree sum minus twice the internal edge count. Its mark
count is the selected mark incidence sum minus marked
endpoints counted along the internal edges: a primal
vertex in two selected faces is subtracted once, and one
in all three is internal and subtracted three times.
These facts are direct from cubicity and polyhedrality.

## Removing the high-mark face types

P4 is impossible from the pair palette: a pentagon with
four marks has a double-marked edge, but P4 has no such
contact. P5 is impossible by the cited local result.
At the marked corner of P1 the two other faces across
its mixed edges are among P1,H3,B2. At least one is P1:
any two of H3,B2 cannot meet each other across the
third incident edge. Hence a mark meeting a pentagon
is shared with another pentagon.

An H3 alternates marks and so all six edges are mixed.
Each neighbor is P1 or B4. Consecutive neighbors must
meet and P1–B4 is forbidden, so the six neighbors
all have the same type. They cannot all be B4 by the
cited saturated-ring exclusion. Thus all six are P1.

B2 has no allowed double-marked contact, so its two
marked vertices on the seven-cycle are separated.
Each pair of mixed edges at one of these marks
adjoins either two P1 or two B4, since its two
neighbors must meet at the marked corner. The two
marks cannot use different pair types. To see this,
the shortest arc between them has length two or three
on the seven-cycle. With length two, their nearest
mixed edges are consecutive, and adjoining P1 and B4
must meet, impossible. With length three they are
separated by a single unmarked edge of B2. The face W
across this edge meets both adjoining neighbors.
Its contact with P1 has two unmarked endpoints:
the corner where W,P1,B2 meet is unmarked, and the
other endpoint cannot be P1's unique marked corner,
as in the simple P1 boundary the edge of W follows
the edge of B2 away from that mark. Thus W must be
P0,P1,H0, or B0 by the P1 row. None of those types
has any contact with B4. This too is impossible.

All four mixed B2 edges therefore have the same
neighbor type. They cannot all meet B4 by the
cited collar/K5 exclusion. They meet four distinct
P1. For any of B2's other edges that are consecutive
to a mixed edge, the adjoining face W sees a P1
across an unmarked edge by the same argument.
This forces W in P0,P1,H0,B0, of which B0 cannot
contact B2. If the two marks have distance three,
all ordinary edges border mixed edges. If they have
distance two, there is a run of three ordinary
edges; the middle one is the only possible exception.
Its neighbor sees the low-type neighbors of the
two outer edges in that run. No H4,B3,B4 can see
P0,P1,H0; and B2 cannot see H3,B2,B0. Thus the
middle neighbor is also P0,P1 or H0.

Now no remaining H4,B3,B4 can meet any of
P0,P1,H0,H3,B0,B2. For H3 and B2 this is the
preceding structural reduction; for the other
four states it is in the pair table. The dual
is connected and has pentagons (Euler gives
6+R), all P0 or P1. Therefore H4,B3,B4 are
absent. On the six remaining face types there
is no double-marked allowed contact, so all
marks are independent in the core. At each mark
there can be at most one H3 or B2: they have no
mutual allowed edge (including same type). The
other faces are P1. Each H3 has three such corners
and each B2 has two, consuming respectively six and
four P1. A mark in no H3/B2 consumes three P1.
Every P1 has exactly one marked corner. This gives
the exact p1 and q counts, the bound (2q\le p1\le6+R),
and the p0 identity by Euler.

## The shared-P1 diamond

Let a,b be P1 sharing their marked vertex v.
They meet along a core edge vu whose other endpoint
u is unmarked. Write X for the third face at v and
Y for the third face at u. We have X in P1,H3,B2,
and Y in P0,P1,H0,B0. For the latter, the edges
shared at u with a and b are unmarked: their
opposite endpoint cannot be v again in a simple
pentagon. Also (X\ne Y); otherwise the same
pair of faces X,a would have two shared edges at
the different endpoints of the a–b edge. If X–Y
is not an adjacency, the two primal triples abX
and abY correspond to two facial dual triangles.
Start with the disk abX and glue Y along its
two consecutive edges at u. There are no extra
identifications by polyhedrality and cubicity.
This four-face disk has boundary length
(deg X+deg Y): five shared edges cancel the
two pentagons' total degree. Its mark count is
(m_X+m_Y-1), since the three shared edges at v
are mixed and the other two unmarked. This is a
simple boundary. The exact small table from the
formula is:

| X | Y P0 | Y P1 | Y H0 | Y B0 |
|---|---|---|---|---|
| P1 | (10,0) | (10,1) | (11,0) | (12,0) |
| H3 | (11,2) | **(11,3)** | **(12,2)** | **(13,2)** |
| B2 | (12,1) | **(12,2)** | (13,1) | **(14,1)** |

Entries are (core boundary length, marks); bold lifts 16.
If X–Y is an adjacency, this table is not applied.

Suppose now that the pentagon adjacency graph is
triangle-free. Neither X nor Y can be a pentagon,
since each sees both a and b. Thus X is H3 or B2
and Y is H0 or B0. The pair table prohibits adjacency
H3–H0, H3–B0, and B2–B0. All these three cases
are bold entries in the applicable diamond table.
The only surviving possibility is X=B2,Y=H0.
In particular H3 cannot occur because each H3
marked corner is shared with two P1. No mark
can avoid all pentagons, by the earlier six-palette
collapse. So if no heptagon is marked, there can
be no marks at all in an avoidance configuration.
The zero-mark theorem then gives the desired
contradiction, proving the closed unbounded case.

## Further bare/marked separation for triangle-free pentagons

In the same triangle-free pentagon setting with
marks on heptagons allowed, every P1 belongs to
one of the disjoint four-P1 bundles of a B2, so
(p1=4b2) and (q=2b2). Moreover B0 cannot see P1.

For the latter claim, any induced path of three
dual vertices with types B0,H0,P1 in any order
has simple disk boundary (14,1), lifting 16.
So adjacent B0 and P1 have identical H0
neighbor sets. Likewise an induced path
B0,B0,P1 in any order gives (15,1), also
lifting 16. Hence each B0 component has the
same P1-neighbor set, every P1 touching the
component sees all its vertices, and all B0
neighbors of that P1 belong to this one
component. Adjacent B0 also have the same
H0-neighbor set by a bare path B0,B0,H0
giving (16,0).
Any two P1 neighbors of one B0 must be
adjacent: otherwise their marks are distinct
(sharing a primal corner would make them
adjacent), and the induced path P1,B0,P1
has (13,2), lifting 16. Thus a B0 sees at
most two P1 by pentagon triangle-freeness.
It sees at most two P0 because three
independent unmarked P0 neighbors together
with B0 make a four-face tree disk with
boundary 16, as in the unmarked proof.

If a P1 touches a B0 component of order b,
its two marked-corner neighbors are neither
B0 nor H0, leaving room for at most 3−b H0.
Every B0 in the component then sees at most
3−b H0 as well. Such a B0 has degree at most
((b-1)+2+(3-b)+2=6) (other B0, P1, H0,
P0 respectively), contradicting degree seven.
Thus B0 has no P1 neighbors. Consequently an
H0 seeing B0 cannot see P1, by the induced
14,1 path rule. Moreover an H0 across any ordinary
edge of B2 next to a mixed edge sees a P1:
their corresponding neighbors meet at that
corner. Thus an H0 that sees B0 can touch B2
only in the possible middle slot of a
three-ordinary-edge run (marks at distance
two). This separation is a necessary
condition, not a proof against the remaining
B2–P1 configurations.

`python3 check.py` replays the exact palette
restrictions, endpoint-word calculation,
disk length table and bare separation
arithmetic. Topology is a written proof,
not Lean-verified.
