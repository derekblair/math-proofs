# Partial triangle truncations of projective 5/6/7 cores

Let the core be a finite simple connected cubic graph polyhedrally
and cellularly embedded in the projective plane, with face sizes
five, six or seven. A mark on a core vertex replaces it by a
triangle and attaches its three incident edges at three distinct
vertices of that triangle, preserving the cyclic local order.
Write q for the number of marks, N for core order, and R for the
number of core heptagons.

**Results.** If the truncated graph has no simple cycle of length
4, 8, 16 or 32, then
`q <= 4 + 13R/3`. If the core has only pentagons and hexagons,
then (q<=3), and any remaining case with q>0 has N<=66.
More precisely, N<=56, 64, 66 for q=1,2,3 respectively.
These bounds are independent of any a priori limit on q.
Separately, on the projectively embedded Petersen core, **all**
120 choices of exactly three marks kill the lifts of **every**
core cycle of length 8 or 16, even though another lift gives an
8-cycle. Thus inspecting even all of the lengths guaranteed by
the unmarked theorem is insufficient. This is not a counterexample
to Erdős–Gyárfás or a resolution of all partial truncations.

## Cycle lengths and the exact face palette

A core simple cycle of length d meeting m marks lifts to every
integer length in [d+m,d+2m]: in each replacement triangle,
choose independently the one-edge or two-edge joining path
between the two required attachment vertices. These paths are
disjoint across marked vertices, so the lifts are simple.
Conversely each simple non-triangle cycle in a partial truncation
uses two external edges at every replacement triangle it meets
(a cycle crosses the triangle cut an even number of times and
the cut has size three). Therefore it visits one contiguous
internal path there and contracts to a simple core cycle.

On a partial-truncation avoidance candidate, write P_i, H_i,
B_i for core faces of sizes 5, 6, 7 with i marks respectively.
A simple core face must have lift interval avoiding {4,8,16,32},
so its type belongs to
```
P0 P1 P4 P5    H0 H3 H4    B0 B2 B3 B4.
```
For two edge-adjacent faces of degrees d,e with m,n marks
and a marks among their two shared-edge endpoints, their
disk-union boundary has degree d+e−2 and mark count m+n−a.
The disk and its simple boundary follow from polyhedrality.
The checker constructs the complete palette and every allowed
endpoint count a∈{0,1,2} by rejecting any interval containing
one of the four powers. In particular:
* P4 can contact only B4 and only with one marked endpoint,
  impossible since four marks on a pentagon force some edge
  with two marked endpoints. Thus P4 is absent.
* Every edge of P5 has two marked endpoints and must meet B4.
* No H3 edge can have two marked endpoints. Its three marks
  therefore alternate around the six-cycle. All six edges
  have exactly one marked endpoint and can meet only P1 or B4.
* H4 has at least two edges with two marked endpoints; each
  can meet only B4 (an H4–H4 contact cannot have two).
* H0 cannot see H3, and if there are no heptagons it can only
  see P0, P1, or H0. Two P0 cannot be adjacent.
These are necessary conditions, not a sufficient avoidance model.

## Mark budget for arbitrary numbers of heptagons

Let p,s,h,j,b be the respective counts of P1,P5,H3,H4,B4.
Let t count the slots belonging to B4 faces whose boundary
edge has two marked endpoints (an edge adjoining two B4
faces contributes two slots). Each B4 has four marks and
three unmarked vertices, hence at most three such slots,
so (t<=3b). Across all B4 faces, (8b-2t) slots have
exactly one marked endpoint, since each mark contributes
two endpoint incidences. A P1 offers exactly two of these
slots. The six mixed slots of each H3 must therefore satisfy
(6h <= 2p + 8b - 2t). Similarly the double-marked
requirements of H4 and P5 give (2j+5s <= t).
Euler for a cubic map gives 6+R pentagons, so p<=6+R−s,
and b<=R. Summing the mark incidences at faces (three per
marked vertex), and noting the heptagon incidence bound 4R,
gives
```
3q <= p + 5s + 3h + 4j + 4R
   <= 2p - 5s + 4b + 4R + t
   <= 12 + 13R.
```

## Pentagon/hexagon cores: all unknown cases have order <=66

Without heptagons the rules also remove P5 and H4. The remaining
palette is P0,P1,H0,H3. Every marked vertex has at most one
incident H3: two would share an edge, and no H3–H3 edge with
a marked endpoint is allowed. Thus it belongs to at least two
P1, giving at most three marks because there are six pentagons.
If an H3 occurs, all six of its distinct neighbors are P1
by the mixed rule, using the entire pentagon population. It
contains all three marks and is the sole H3 since no marked
vertex sees two. Without H3, each mark belongs to three P1,
so q<=2; their count p is exactly 3q.

We will use two elementary topological facts about the
simplicial dual. There is no contractible nonfacial triangle
in any projective 5/6 core, regardless of markings. Indeed,
lift such a triangle to the sphere and consider both
triangular disks it bounds. In a triangular disk with m
interior vertices and S edges from boundary to interior,
there are (3m-S) edges among interior vertices, by Euler.
We have m>=3 since otherwise some interior vertex has degree
at most four, and m=0 means the triangle is facial. Planarity
bounds (3m-S<=3m-6) and hence S>=6. The two side counts
sum to the boundary degree sum minus six, at most twelve,
so both equal six. Choose a contractible nonfacial triangle
with inclusion-minimal actual disk in the projective plane.
The interior graph on its actual disk side is a maximal
plane triangulation by equality, with triangular outer face.
If there are exactly three interior vertices their degree
sum is (6+2*3=12<15), impossible. Otherwise that outer
triangle is a strictly inner contractible nonfacial triangle,
contradicting minimality.

The second fact is that two essential simple curves on the
projective plane meet (their mod-two intersection is one).
Fix an essential dual triangle C, if one exists. Every
nonfacial dual triangle intersects C. Near vertices belong
to the closed neighborhood N[C]; far vertices do not. If
there is no essential triangle take near empty. There are
at most six outer-near vertices and at most nine near vertices:
the three C vertices have at most twelve edges to their
outside neighbors; the six facial triangles along the edges
of C force at least six repeat attachments. Indeed, any outer
vertex adjacent to t vertices of C is third vertex of at most
t−1 of those triangles: for t=1 or 2 this is simpliciality,
and for t=3 a third such triangle would close a three-cycle
inside its link of length at least five.

Call H0 dirty if it sees P1, otherwise clean. It cannot see
H3, so every clean H0 sees only H0 and P0. At the marked
corner of a P1, its other two incident faces are non-H0,
and both share an edge with the P1. Thus each P1 sees at most
three H0, so there are at most 3p dirty H0.

A far clean H0 has a chordless link: any triangle through it
is disjoint from C and hence facial. Four H0 seats in that
six-cycle always give three seats inducing one edge and an
isolated vertex (checked exhaustively). Together with the
center they give a four-hexagonal facial triangle-plus-leaf,
a disk whose boundary has length 24−8=16 and no marks.
So it has at most three H0 neighbors. Since P0 are independent,
its link alternates three H0 and three P0. For each of its
three H0 neighbors w there are exactly two common neighbors
(the P0 facial thirds of their edge); a third common neighbor
would give a nonfacial triangle with the far clean H0. If w
had a third P0 neighbor, their two separate third P0 would
make an induced P0–H0–H0–P0 path. The four unmarked faces
glue to a disk of boundary length 22−6=16, impossible.
It follows that every such H0 support w has exactly two P0,
so cannot itself be far clean. Its two P0 seats flank at most
one position in its six-cycle link. Thus each far clean H0
needs three distinct supports, outer-near or dirty, and no
support is shared between far clean H0.

At q=1 we have p=3, at most nine dirty H0, at most nine near
H0 and at most (6+9)/3=5 far clean H0. Therefore H0<=23 and
(N=2(H0+6-1)<=56). At q=2 or q=3 all six pentagons are
P1 and no P0 exists, so there are no far clean H0; near and
dirty together give H0<=9+18=27. Hence N<=64 without H3
(q=2) and N<=66 with the single H3 (q=3).
At q=0 the separate unmarked projective-fullerene theorem
supplies a cycle of length 8 or 16. We have not resolved
all of the remaining bounded q>0 cases.

## A universal 120-pattern Petersen obstruction

The ten triangular facets on dual vertices 0 through 5 are
```
012 013 024 035 045 125 134 145 234 235.
```
This is a connected closed simplicial surface: each edge
lies on two triangles and the vertex links are five-cycles.
Its Euler characteristic is one, so it is the projective
plane. Its geometric dual is a simple cubic polyhedral
Petersen graph with ten vertices. Any eight-cycle uses eight
core vertices, so with exactly three marks it contains one,
two or three marks. The entire associated lift interval
lies in [9,14]; no power of two occurs. There are no
sixteen-cycles on ten vertices. Nevertheless every pair
of distinct primal vertices lies on some pentagonal face:
in the simplicial dual this means every pair of triangles
intersects, which is true of the listed triangles (no
complementary pair). Thus some pentagon has two or three
of the three marks, and its lift interval contains 8.

The reduction checker `check-reduction.py` verifies all embedding incidence data and this
claim for every one of the 120 subsets. It also constructs
the truncated adjacency graph for each, checks cubicity and
finds an actual 8-cycle. Finally it checks the colored face
palette, circular slot facts and arithmetic above with exact
Python. The surface and lifting arguments are written proofs,
not Lean-verified.
