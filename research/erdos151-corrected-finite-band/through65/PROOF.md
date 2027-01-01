# Erdős #151, K4-free H(n)=13 at n≥65

**Claim.** Every K4-free graph G on n≥65 vertices with H(n)≤13 has
a set avoiding all inclusion-maximal cliques of size at least two of
size H(n). The argument settles the non-edge-colorable case with a
fixed 13-vertex free set; the edge-colorable case uses H(n) itself.
This addresses all but the possible orders 61–64 of H(n)=13.
The unrestricted problem remains open. This is a paper proof relying
on published Ramsey computations, not a full Lean formalization.

## Inputs

- K4-free reduction, edge-colorable case, 7-link extension, minimal
  uncolorable core, triangle count T(F)≥e(F), and the anchor gluing
  conventions: [pinned Palomar Proofs/Twelve.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean),
  [ThroughEleven.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/ThroughEleven.lean),
  [BikovAndSeymour.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/BikovAndSeymour.lean).
  The noncolorable Palomar residual routines work without knowing H:
  the 4-anchor routine for Δ≤11 deletes ≤26 and yields 12 at order≥54;
  the 3-anchor routine for Δ≤10 deletes ≤19 and yields 11 at order≥47.
  Their use of H≥12 or H≥11 is in the separate colorable branch; their
  residual threshold is R(3,8)≤28.
- [Goedgebeur–Radziszowski](https://arxiv.org/abs/1210.5826),
  Theorems 6/7, Tables 7/8: R(3,10)≤42, R(3,11)≤50,
  e(3,11,49)≥237, e(3,12,57)≥299. Here e(3,k,r) is the minimum
  edge count of a triangle-free r-vertex graph of independence <k.
  Also R(3,9)=36 (see their cited original result and uniqueness).
- [McKay–Zhang](https://doi.org/10.1002/jgt.3190160111),
  R(3,8)=28; R(3,4)=9 and R(3,3)=6 are classical small facts.
- [Bikov–Nenov](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf),
  every K4-free graph arrowing monochromatic triangles under two edge
  colors has at least 21 vertices.
- [Primary R(3,13)≥61 witness](https://arxiv.org/abs/2603.09172),
  so n=61 is the earliest *possible* H(n)=13. No claim that H(61)=13.

## Residual lemmas

Call a vertex active if nonisolated in the edge-minimal G-subgraph F
that admits no 2-edge-coloring avoiding monochromatic triangles. Its
F-degree is at least 8, each F-edge belongs to at least two F-triangles,
and every ambient lone edge is outside F. Assume Δ(G)≤12. Either of:

- any 57-vertex R containing an active vertex has ambient-free size 12;
- any 49-vertex R containing an active vertex has ambient-free size 11.

Proof. For either pair (r,h), assume no ambient-free h-set. Then for
Q=G[R], Δ(Q)≤h−1, since each open neighborhood is ambient-free:
it contains no triangle by K4-freeness and no edge can be ambient lone.
If Q does not have a monochromatic-triangle-free 2-edge-coloring, use
the respective Palomar anchor routine quoted above; relative free
sets in induced subgraphs are ambient-free. This leaves only the colored
case. Add every ambient lone edge of Q to both colors; each becomes a
triangle-free graph of independence<h. Each such graph has δ≥7:
if a vertex had degree≤6, its nonneighbors excluding itself number
at least 50 or 42, respectively, giving an independent h−1 by the
quoted Ramsey bounds; adjoining the vertex is a contradiction.

Let m be the number of ambient lone edges of Q, and k the number of
active vertices in R. Sum the edge lower bounds in the two augmented
colors, using e(Q)≤floor(r(h−1)/2). For r=57 this yields m≥2·299−313=285,
and for r=49 yields m≥2·237−245=229. Active vertices have at most
four incident lone edges even in all of G; the other residual vertices
have at most h−1 in Q. Thus 2m≤(h−1)(r−k)+4k. For r=57 we get k≤8,
and for r=49 get k≤5.

Now an active residual vertex of ambient-lone residual degree ℓ≤4 has
at least 14−2ℓ nonlone residual edges (sum the augmented degrees).
At most 4−ℓ incident nonlone edges anywhere in G can be outside F,
because its F-degree≥8 and total degree≤12. So it has at least
14−2ℓ−(4−ℓ)=10−ℓ≥6 F-neighbors in R, all active. In r=49 this is
immediately impossible, and in r=57 even k=8 is impossible by Turán's
K4-free mean degree bound ≤2k/3<6. This proves both claims.

## Finding a cheap one- or two-anchor deletion

If Δ(G)≥13, an open neighborhood gives 13. If G admits a triangle-
monochromatic-free edge 2-coloring, augment one color with ambient lone
edges and take an independent H(n)-set. Otherwise proceed with the
nonempty minimal core F above; its active support has ≥21 vertices.

A single active v may keep any G-independent set of F-neighbors and
delete v plus its other neighbors. If this costs at most 8, at least
57 vertices remain when n≥65, including an active vertex because F
has ≥21. Choose a residual 57 containing an active vertex and use
the first residual lemma; gluing gives 1+12. Let β(v) be the largest
G-independent set in N_F(v). Thus in the remaining case no active
has G-degree≤10 (β≥3), an active vertex of degree 11 must have β≤3,
and any active of degree 12 must have β≤4.

For an F-edge uv, write d=|N_G(u)∩N_G(v)|. At u keep v and an
independent set of size r_u from X_u=N_F(u)∖({v}∪N_G(v)); define
r_v similarly. The common ambient neighbors lie in both deleted
blocks, so the total deletion (including both anchors) is at most
deg_G(u)+deg_G(v)−d−r_u−r_v. Keeping these vertices is legal because
each kept edge is F/nonlone, keeps the neighboring anchor, and the
kept sets are independent. We always have r_i≥2 when d≤4, ≥1
when 5≤d≤6, and ≥0 otherwise, by |X_i|≥7−d and triangle-freeness.
If deletion costs ≤16, leave a residual 49 with an active vertex
as before and use the second residual lemma, giving 2+11.

If an active vertex of degree 11 remains, its β≤3. Its ambient
link on F-neighbors cannot have max degree≤2: every triangle-free
path/cycle graph on at least 8 vertices has independence number ≥4
(each path or cycle component has independence at least 2/5 its
order). Some edge from it in F therefore has ambient d≥3. On this
edge degree sum≤23, and the basic r bounds give d+r_u+r_v≥7.
This is a cheap two-anchor deletion, a contradiction. Consequently
all active vertices still under consideration have G-degree 12.

Assume there is no cheap two-anchor deletion. In degree sum 24,
the basic r bounds forbid d=4, d=6, or d≥8. If d=5 then at each
endpoint |X_i|≥2, and if |X_i|≥3 we could take r_i≥2 instead of 1
by triangle-freeness, giving d+2+1≥8. Thus each endpoint has
|X_i|=2, which forces all 5 common neighbors into the 8 or more
F-neighbors. A common neighborhood of an edge is independent by
K4-freeness, contradicting β≤4. If d=7 then any nonempty X_i gives
cheap deletion; thus X_i is empty, forcing all seven common
neighbors into the F-neighborhood, again contradictory. Therefore
all F-edges have ambient codegree at most 3.

Seymour's T(F)≥e(F) means the average F-edge codegree is ≥3.
The preceding upper bound forces each F-edge to have codegree exactly
3 in F and in G. In particular F-neighbor induced links coincide
with the ambient induced links on those vertices: if y and z in
N_F(x) were joined in G but not F, z would be an extra ambient
common neighbor of the F-edge xy. Thus every F-link is cubic. If
β(u)≥4, choose an independent four-set in that link containing v.
Use other three as r_u along the F-edge uv, and r_v≥2; then
d+r_u+r_v≥3+3+2=8 and the two-anchor deletion was cheap. Therefore
β(u)≤3 for all active u. By R(3,4)=9 and the minimum F-degree,
every nontrivial link has order eight and is Wagner.

## Square branch without a unique-cone assumption

Use the pinned cubic branch, where every F-edge has equal G/F codegree
three, every nonisolated F-link is cubic on eight vertices, and the
ambient graph on the F-neighbors agrees with the F-link. Such a link
of independence at most three is the Wagner graph W. To see this,
an eight-vertex cubic graph of girth at least five would have at least
1+3+6=10 vertices by the radius-two ball bound. Thus the triangle-free
link has a square S. There are four edges from S to its complement,
so the four-vertex complement also has four edges and must be a
square. Cross edges form a matching. Up to dihedral relabeling the
matching either identifies the cycles (a cube, of independence four),
or identifies the first cycle with one of the two other Hamiltonian
cycles of K4 (equivalent by a dihedral relabeling). The latter is
Wagner. Its two squares have matching cross edges, and direct
inspection of W=C8 plus the opposite chords gives at most two common
neighbors for any distinct nonadjacent pair.

Take S in the link of p as anchors. At each s retain its two
neighboring square anchors and its match q_s in the other square.
Retained triples are independent in G since G[N_F(p)]=F[N_F(p)],
and all retained edges are in F, hence ambient nonlone. Each q_s
survives every deletion block, being nonadjacent to the other
anchors. Write D_s for the unretained G-neighbor block of s. Two
consecutive anchors' blocks intersect in the three common neighbors
of their F-edge, all erased. If M is the fourfold intersection,
equal codegrees on F-edges imply that each member of M is an
F-neighbor of each anchor. In the Wagner link of any anchor s it
would be a common neighbor of the two square neighbors of s;
these are nonadjacent. Thus |M|≤2. Pointwise along C4, the number of
adjacent pairs within an anchor-incidence set of multiplicity m
is at most m−1 unless it contains all four anchors, in which case
there is one extra. Therefore the union of the four blocks has
size at most their total size minus 12 plus |M|. In particular,
the total deletion including four anchors is ≤ 4+4(Δ(G)−3)−12+2.
A former script that claimed a stronger |M|≤1 used the wrong
cyclic order of the square. The 21-vertex Fano flag graph explicitly
refutes that stronger universal claim; it is neither assumed nor
needed here.

For Δ(G)≤12 the deletion is ≤30, so at n≥65 choose 35 residual
vertices including an active vertex. We show this set has an
ambient-free 9-set. Otherwise the induced Q has maximum degree≤8.
If Q is not 2-edge-colorable, use its own minimal triangle-Ramsey
core and retain three independent nonlone neighbors at an active
vertex as in the one-anchor argument. This deletes at most six,
leaving ≥29, from which the Palomar induced-graph free8 lemma and
H(28)≥8 yield eight; gluing its anchor yields nine. If Q is
edge-2-colorable, its two lone-augmented triangle-free colors each
have independence≤8 and hence at least 140 edges by Goedgebeur–
Radziszowski, Table 14: the unique (3,9;35) graph is 8-regular with
140 edges. Since Q has at most 140 edges, both augmented graphs must
equal Q and all its edges are ambient lone. Each residual vertex
then has eight ambient lone neighbors, contradicting the at most
four at any active vertex. This proves the residual assertion.
Gluing the four original anchors gives thirteen and completes the
claim.

## Computational scope

The only new executable supplied here is a transparent finite
arithmetic check of the two degree thresholds, and the complete
source is the paper proof. No Lean verification is claimed for this new theorem.
