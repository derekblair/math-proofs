# Projective cubic maps: one heptagon and a large-face excess bound

**Theorem.** Let G be a finite simple connected cubic graph
polyhedrally and cellularly embedded in the projective plane, all of
whose faces have degree at least five. Put
`R = sum over faces of degree >=7 of (degree-6)`.
If G has no simple cycle of length 8 or 16, then
`|V(G)| <= 32+76R/3`. If its dual has no essential triangle,
the stronger `|V(G)| <= 10+68R/3` holds. In fact **no such G
exists for R<=1**. Hence projective fullerenes and maps having
pentagons, hexagons and a single heptagon all have a simple cycle
of length 8 or 16. There is no order or edge-width restriction for
those two classes. The general problem with arbitrarily large R,
and the unrestricted Erdős–Gyárfás conjecture, remain open here.

## Dual language and three local certificates

Use the geometric dual simplicial triangulation D: polyhedrality
gives simple face boundaries and pairwise intersections, cubicity
gives triangular faces, and a duplicated triangle on the same three
dual vertices would give three parallel primal edges. Write P, H,
and B for dual degree 5, 6, and >=7, respectively, and also write
P,H,B for the corresponding counts when clear. Euler gives
`P=6+R`. Also `B<=R` and the sum of degrees of the B vertices
is `6B+R<=7R`.

Two adjacent P give a simple cycle of length 8, so P is independent.
A dual induced tree on four vertices gives a simple primal boundary
whose length is the sum of the four facial degrees minus 6. An
induced triangle plus a leaf, with the triangle facial in D, gives
the sum minus 8. Indeed, two distinct primal faces sharing a
vertex must share an edge there by cubicity. In the tree, glue
one face at a time along the only edge into the existing patch.
In the facial triangle, the three corresponding faces share a
primal vertex; after gluing the first two, glue the third along the
two consecutive edges at that vertex. Then glue the leaf along its
only edge. The induced adjacency condition and cubicity rule out
extra identifications, so each construction gives a disk and its
simple boundary. The configurations used below are:
* four H in a facial triangle plus leaf: `24-8=16`;
* induced P-H-H-P path: `22-6=16`;
* degree-7 center and three independent P leaves: `22-6=16`;
* one degree-7 center, one P and two H forming a facial triangle
  plus leaf (in either role for P): `24-8=16`.

## A separator with three small vertices forces an 8-cycle

Assume no simple 8-cycle. Every contractible nonfacial triangle
of D contains a B vertex.

To prove it, take the spherical double cover. The lifted dual is
again a simple simplicial triangulation: a copy of one vertex
determines uniquely the copy of an incident edge or triangle. A
contractible nonfacial triangle C lifts to two disjoint simple
triangles; fix one, whose sides are two triangulated disks. For
each disk write r_i for the number of neighbors in its interior
of boundary vertex i, and S for sum r_i. Each r_i is positive
because each boundary edge has a triangular face on this side
and the disk is not just that face. Every interior vertex retains
its full degree, at least five. Therefore there are m>=3 interior
vertices (if m<=2 their degrees are at most 4). Disk Euler gives
3m+3 edges, so the induced planar simple graph on m interior
vertices has 3m-S edges, at most 3m-6. Thus S>=6 on both sides.

More explicitly, on each side the primal triangles incident
to boundary vertices form a cyclic collar of S distinct primal
vertices. Each of the three boundary edges contributes its
unique triangular face on that side. At boundary vertex i the
disk link goes through r_i distinct interior neighbors; its
r_i-1 intervening triangles with exactly one boundary vertex
connect the two boundary-edge triangles by a path of length r_i
in the primal. These intervening triangles are disjoint across
the three paths, so the paths concatenate into a simple cycle.
The two collar cycles are joined by three primal edges, one
dual to each boundary edge (call them rungs).

These collars and rungs also exist as distinct vertices and
edges in the original primal map, even if the far side of the
projective triangle is not a disk. The two local sides of a
contractible embedded triangle are distinct at each vertex.
All collar triangles project to triangles containing at least
one original vertex of C. None contains a vertex of the other
lift of C: any edge between original C vertices already lifts
along the two disjoint copies of C. A triangle with exactly one such
vertex is assigned to a unique corner sector of a unique
vertex of C. A triangle with two is incident to the unique
edge of C joining them, and can only occur on its own side.
No facial triangle contains all three vertices of the nonfacial
C. Covering maps preserve these corner and edge incidences.
Thus no two distinct collar vertices or rungs are identified.

If every boundary degree is <=6, the incident interior-to-
boundary counts on the two sides sum to at most 12: at
boundary vertex i their sum is deg(i)-2. Both sides then
have S=6 and all boundary degrees are six. The three r_i
are in {1,2,3}, sum to six, and some equals two (otherwise
the sum of three odd numbers would be odd). At that vertex
the two corresponding rungs attach at distance two on both
collars. Use the two-edge arc on one collar, the four-edge arc
on the other, and the two rungs: a simple 8-cycle. This proves
the separator claim.

**Single large vertex refinement.** If R=1, no contractible
nonfacial triangle is possible under absence of 8. It would
contain the unique B by the separator claim, so the two disk
values of S sum to at most 13, and one is six. On that side
the interior-induced simple planar graph on m vertices has
exactly 3m-6 edges, so is a connected maximal plane triangulation
with triangular outer face C'. If m=3, the degree sum of the
three interior vertices is `6+2*3=12<15`, impossible. If m>3
the triangle C' is nonfacial in the full triangulation: its
inner side contains other interior vertices and its outer side
contains the original boundary. Each edge of C' has a full
triangle on its exterior, whose third vertex lies on the
original boundary (otherwise the triangle belongs to the
interior-induced graph, contradicting its outer face).
In particular every C' vertex is adjacent to the chosen
lift of C. The other lift of the sole degree-seven vertex
cannot be adjacent to the chosen lift of C: the only edges
in the original graph from that vertex to the other two
vertices of C are already lifted along the two disjoint
lifts of C, and there is no loop. Thus C' has all vertices
of degree at most six. Its vertices project distinctly
(they are pairwise adjacent in a loopless graph), so its
projection is a simple contractible nonfacial triangle.
Faciality of the projection would lift, a contradiction.
The separator claim now yields 8.

## Distinct supports for far clean hexagons

Call an H clean if it touches no B and dirty otherwise. Fix an
essential triangle C if one exists. Two essential simple curves
in the projective plane meet (their mod-2 intersection number
is one). So every essential graph triangle shares a vertex
with C. Near denotes the closed graph neighborhood N[C], and
far its complement. If no essential triangle exists take the
near set empty. Every triangle through a far clean H is facial:
a contractible nonfacial one would contain a B by the separator
claim, and an essential one would force its vertex near C.
In particular the link cycle at this H is chordless.

In a six-cycle any four or more selected positions contain
three inducing an edge and an isolated vertex. If a far clean
H had four H neighbors this gives the four-H 16-cycle patch.
P independence bounds P neighbors by three, so a far clean H
has three H and three P, alternating. Let w be one of its H
neighbors. Their two common neighbors in the facial triangles
along the edge are P; there is no other common neighbor because
all triangles through the far clean H are facial. If w had a
third P, these two H and their distinct unshared P neighbors
give an induced P-H-H-P 16-cycle patch. Thus w has exactly two
P, so is not far clean. Its two P neighbors must flank the
far clean H in the six-cycle link of w. Two distinct P seats
can flank at most one position. Therefore each far clean H
has three H supports and all supports are distinct across
all far clean H. Supports are either dirty H or near H
strictly outside C (no vertex of C touches a far vertex).

## Excess bound

If C exists, N(C) outside C has at most `6+R` vertices.
Indeed the three C edges have six triangular facial incidences
whose third vertices are outside C. If one outside vertex has
t neighbors on C, it contributes at most t-1 incidences:
for t<=2 this is simpliciality; for t=3 the three link edges
would themselves close a cycle in a link of length at least
five. Hence the six incidences account for at least six
duplicates among at most `12+R` edge attachments to C.
Thus `|N[C]|<=9+R`. The number of dirty H is at most `7R`
by the total degree of B. Distinct supports bound the far
clean count by `(6+R+7R)/3`. Adding near H and dirty H to
the far clean count gives `H<=11+32R/3`. The number of dual
vertices is `P+H+B<=17+38R/3`, and the original cubic order
is twice the dual order minus two, proving the first bound.
If no C exists, there are only dirty supports, so
`H<=7R+7R/3`. This yields the stronger second bound.

## Closure for one heptagon (and zero)

For R=0 no B exists and P=6. If no essential C exists,
distinct supports force all H absent, contradicting `30`
P–H edges. Otherwise at most nine H are near. Total P-degree
gives the nonnegative hexagon defect sum `3H-30`, where a
hexagon's defect is 3 minus its P-neighbor count. Each far H
has three distinct supports of defect one. Hence
`3H-30>=3(H-9)`, impossible.

Now take R=1 and denote the unique heptagon vertex by Z.
P=7. It has at most two P neighbors: any three independent
P with center Z give the forbidden star. Thus there are
at least 33 P–H edges and H>=11. If no essential C exists,
at most seven H are dirty, and the distinct supports give
at most floor(7/3)=2 clean H, contradiction.

No essential triangle C can contain Z. Otherwise all dirty H
would be near, and there are at most nine near H (at most ten
near vertices, one of which is Z). There are at most seven
outer near H, so distinct supports bound the number of far H
by two. This forces H=11 and nine near H; thus every vertex
of N[C] other than Z is H. The two H on C then have no P
neighbors, leaving only nine H to accommodate the at least
33 P–H edges, contradiction.

By the single-large-vertex refinement Z lies in no contractible
nonfacial triangle either, so its seven-cycle link is chordless.
If it had one or two P neighbors, they would be independent;
on a seven-cycle with one or two independent marked positions
one can choose three positions, exactly one marked, inducing
one edge. The finite seat fact is checked exhaustively by
`check-foundation.py`. Choosing those three plus Z again gives a forbidden
16-cycle patch. Thus all seven neighbors of Z are H.

In fact no P sees any neighbor of Z. If P vertex p sees such
an H vertex w, then p is not adjacent to Z. Let x be either
of w's cyclic neighbors in the link of Z. The facial triangle
Z,w,x together with p would give a forbidden triangle-plus-leaf
patch unless p is also adjacent to x. This propagates in both
directions around the seven-cycle, impossible for degree-five p.
Thus all dirty H have zero P and are ineligible as supports.

There are now 35 P–H edges, all meeting clean H, which requires
at least twelve clean H. For the essential C necessarily avoiding
Z, its vertices have degrees <=6, so at most nine are near and
at most six are outer near. Because dirty H cannot serve as
supports, these six outer seats accommodate at most two far
clean H. Thus there are at most eleven clean H, contradiction.

## Verification scope

The elementary finite cases and the arithmetic are independently
checked by `python3 check.py`. The embedded graph and topological
arguments above are written proofs, not Lean formalizations.
No external fullerene census, cyclic edge-connectivity theorem,
solver, or current-network access is used.
