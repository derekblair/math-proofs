# Order 62: a 40-residual transfer and unconditional structural cuts

Let G be K4-free with Δ(G)≤12, and let F≤G have minimum active
degree at least eight and all F-edges in ambient triangles.
A vertex is active if it has an F-neighbor. A set is ambient-free
when it contains neither a G-triangle nor an ambient lone edge
(an edge in no triangle). This is not a full order-62 theorem.

## R40: 14 low-lone-degree vertices give an ambient-free 10-set

Let R have order 40 and contain at least 14 vertices whose ambient-lone
degree in G[R] is at most four. Active vertices satisfy that condition
because their at least eight F-edges are in ambient triangles and Δ(G)≤12.
Assume it lacks an ambient-free 10-set. Then Q=G[R] has
maximum degree at most nine, because an open neighborhood
of any vertex is ambient-free. If Q has no good 2-edge coloring
(no monochromatic triangles), use the pinned Palomar
ThroughTen.lean noncolorable H10 routine at maximum degree nine
and order 40. The pinned [source at lines 1030–1120](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/ThroughTen.lean#L1030-L1120) uses its matching H=10 premise only in the
separate colorable branch; the one/two-anchor noncolorable
argument actually constructs a free set of size ten. A set
free relative to Q is ambient-free in G. Hence Q is good
2-edge-colorable.

Add all ambient lone edges within R to each color. Both
augmented triangle-free colors have independence below ten,
so both have at least 161 edges by
[Goedgebeur–Radziszowski, Table 5](https://arxiv.org/abs/1210.5826).
Let e=e(Q), m be the lone edges in Q, and t=e−m. We have
e≤180, e+m≥322, and m≥142. Mark any 14 of the stated low-lone-degree vertices.
Lone degree in R is ≤4 at each marked vertex and ≤9 elsewhere;
thus 2m≤14·4+26·9=290, so m≤145. The total deficit δ relative
to these vertexwise lone caps equals 2(145−m)≤6.

Consider the graph P=Q minus the ambient lone edges. It
contains every triangle of Q. At a marked vertex with deficit
δ_v, its degree in P is ≤min(9,5+δ_v). Mantel bounds its link
edges by floor(deg_P²/4), at most 6+(7/2)δ_v (verify degrees
5 to 9; the largest increment from 6 is 14 at δ_v=4).
At an unmarked vertex, deg_P≤δ_v, so its link contributes
at most (7/2)δ_v as well (in particular δ_v≤6).
Thus the number T of triangles satisfies
  3T ≤ 84+7(145−m).

Choose a good coloring minimizing the number of blue nonlone
edges. A nonlone edge not flippable in isolation must be the
sole minority in some triangle, which witnesses at most one
unflippable edge. Thus at least t−T nonlone edges are flippable,
all red by the minimization. Make a graph on these red edges,
joining two if co-triangular in Q. This conflict graph is
triangle-free: three pairwise intersecting graph edges form
either a triangle (cannot be entirely red) or a star, in which
three co-triangular pairs force K4. An independent set of
flippable red edges can be flipped simultaneously. The allowed
interval of blue edge counts is [161−m,e−161], width e+m−322.
It therefore suffices to find a flip set larger than that width.

For m=142,143,144, the triangle caps are respectively 35,32,30.
For width zero these give at least one flippable edge; for
width one at least three flippable edges give an independent
pair; for width two at least six give an independent triple
(by R(3,3)=6). These exact scalar implications are in Counts.lean.

If m=145, caps are tight. All unmarked vertices have lone
degree nine and no incident P-edge; each marked has lone
degree four and deg_P≤5. Thus T≤28 (from 14·6/3). If e≤179,
the same flip argument works: width at most two, with at
least 6 flippable edges when e=179 (34−28), at least 5 when
e=178, and at least 4 when e=177 (least possible).
If e=180, P is 5-regular on the 14 marked vertices and t=35.
We show it has T≤26, giving ≥9 flippable edges, and hence
independent four in their conflict graph by R(3,4)=9,
larger than width three. This finishes the proof.

### A link equality lemma for the tight 5-regular case

In a 5-regular K4-free graph P on 14 vertices, call a vertex
good if its five-vertex link has the Mantel maximum 6 edges
(then the link is K2,3); otherwise bad. Suppose the total
link deficit from six is at most three, so there are at most
three bad vertices.

At a good v write its link sides A={a,a'} and B of size three.
Suppose a is also good. Its neighbors are v, B, and one extra y.
In the K2,3 link of a, v is adjacent exactly to B (v is already
saturated by A and B), so y is on the same side as v and joins
all of B.

If a' is bad, its extra neighbor y' must differ from y; if
equal its link would also be K2,3. Each b∈B has neighbors
v,a,a',y and one other t. Among the first four, the only
edges are v–a, v–a', a–y, and t can meet at most two (v,a
are already saturated). Thus every b∈B is bad, yielding at
least four bad vertices including a', contradiction.

If both a,a' are good and share extra y, the seven vertices
A,B,{v,y} induce K2,3,2, with A and {v,y} saturated. Each
b∈B has those four neighbors plus one which cannot join
any of the four saturated vertices, so its link has exactly
four edges. Already B contributes six deficit units.

If both a,a' are good with different extras y,y', then
each b∈B has v,a,a',y,y' as its saturated neighborhood:
its link has four edges plus at most the edge yy'. If this
edge is absent the deficit is again six. If present, then
all eight vertices v,A,B,y,y' are saturated, an entire
component. The other six vertices would need to form a
5-regular K6, contradicting K4-freeness.

Therefore under total deficit ≤3, each good v has both
smaller-side neighbors bad. The at least eleven good vertices
would produce at least 22 incidences with bad vertices, which
is impossible since the at most three bad vertices have total
degree at most 15. So the total deficit is ≥4 and
3T≤14·6−4=80, giving T≤26 as required.

## Order-62 consequences

1. Any legitimate three-anchor deletion costing ≤22 and
   preserving ≥14 active vertices gives free13 at n=62.
   In particular any such certificate on a core of support
   at least 36 works. As a concrete global slice, every
   order-62 core of minimum F-edge codegree≥3 with support
   ≥36 is solved: use the order-63 proof's three-anchor
   constructions at cost ≤22 (exact cubic or some high edge).
   They apply with ambient codegree larger than four too:
   when a wing has ambient d≥5, the baseline score d+r≥6
   (keep one extra at d=5; none needed at d≥6). Thus any
   ambient high wing already pays the needed D22 budget
   without the overlap, while overlap is only used when
   both ambient wings have d=3. A uniform Petersen or
   Wagner core is itself good-edge-colorable, as in the
   order-63 companion, independent of support.

2. Historical R55 slice, now superseded by the unconditional anti-pair
   proof below: a core with support ≥25 cannot have an F-edge bv of
   ambient codegree ≥6 in an order-62 counterexample.
   For ambient codegree ≥7, keep seven ambient common
   neighbors at one anchor, so D≤6 and R56 can contain ≥15
   actives by support≥21. This gives twelve by the existing
   R56 bound; the same works for ambient codegree six if
   an endpoint has ambient degree≤11. Otherwise retain
   precisely all six ambient common neighbors at b of
   degree twelve, deleting seven and leaving R55. These
   neighbors are independent and nonlone, with at least
   two F-active protected vertices (minimum F-codegree two).
   Each such x loses b and both ambient common neighbors
   of bx, or more: its F-edge bx has at least two F-common
   neighbors and they are erased by b because the kept
   set is independent.

   In a bad 55-residual of maximum degree≤11, the usual
   Palomar noncolorable branch already gives twelve.
   In the colorable branch each augmented color has ≥269
   edges by Goedgebeur–Radziszowski Table 8, so the combined
   degree sum is ≥1076. The generic capacity is 55·22=1210,
   lowered by seven per active, and by one per each excess
   erased neighbor beyond one at an active. Thus writing
   k for residual actives and s for their excess sum,
   7k+s≤134. We have k≥18 (support≥25) and s≥4 from the two
   protected actives. Hence k=18, support=25, and seven
   erased vertices all active. The F-cross cut ≤k+s≤26.
   Their summed F-degree ≥56 gives at least 15 F-edges
   inside D. The anchor is universal on D and the other
   six vertices induce a triangle-free graph, giving at
   most 6+9=15 ambient edges. Equality forces G[D]=F[D]
   and K3,3 on the six non-anchor vertices. The other
   endpoint v lies in D and hence has three common
   neighbors with b inside D. But all six ambient common
   neighbors of bv were retained. Contradiction.

## Sources and replay

[Palomar exact source pin](https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd),
ThroughTen.lean and Twelve.lean.
[Goedgebeur–Radziszowski](https://arxiv.org/abs/1210.5826),
Tables 5 and 8.
[Bikov–Nenov support lower bound](https://ajc.maths.uq.edu.au/pdf/77/ajc_v77_p035.pdf).
Previous R56 and order-63 source are corrected #179 proofs.
`lean Counts.lean | diff -u LEAN.log -` replays seven
arithmetic implications using Lean 4.27.0. Graph arguments
here are prose. Neither n=61 nor n=62 is wholly solved.

## A global core-support cut: at most 35

The preceding consequences combine with a 47-residual test to
extend the complete order-63 proof to every order-62 core with
support at least 36, including mixed codegrees.

The R47 test concerns two adjacent F-edge anchors whose total
deletion costs at most 15 and which each retain an independent
pair of F-neighbors outside the opposite anchor and their ambient
common neighborhood. The four pair members are distinct, survive
the deletion, and each loses at least three neighbors (one anchor
and at least two of its F-common neighbors with that anchor).
Choose 47 residual vertices including the four protected and at
least 17 actives, possible if support≥32. A bad residual Q has
Δ≤10 and must be edge-2-colorable by the pinned Palomar H11
noncolorable branch. Both lone-augmented colors have ≥209 edges
(Goedgebeur–Radziszowski Table 7). The combined degree sum is
≥836, while generic cap is 47·20=940. Each active lowers the
cap by at least 6 (d_Q≤10 and lone degree≤4); each of the four
protected lowers it by one more (d_Q≤12−3=9). Therefore the
deficit is at least 17·6+4=106, but at most 104 is allowed.

Now suppose support≥36. All ambient F-edge codegrees≥6 are
excluded by the preceding R55 cut. The n63 link-compression
argument on an ambient-codegree-five F-edge produces a valid
two-anchor deletion costing at most 15 with the four protected.
The same holds on ambient-codegree-four F-edges if either
endpoint has ambient degree≤11 or either anti-neighbor pool
has an independent triple (choose two of the triple as protected).
Thus the n63 exact high-edge restrictions all transfer at n62
by R47. Each n63 three-anchor step costs at most 22 and
automatically leaves at least 14 actives with support≥36; so it
transfers by R40. The n63 locally Wagner/Petersen nonarrowing
end branches do not use the ambient order beyond excluding the
65-vertex graph. Therefore the whole n63 proof, including its
exact marked-link census and mixed-case charge, runs on this
slice at n62. Any remaining n62 candidate must have support ≤35.

## Unconditional elimination of all ambient codegrees ≥6 on F-edges

There is a useful strengthening of the anti-neighbor argument
at order 63. For every F-edge bv in a minimal triangle-Ramsey
core, the set X=N_F(b)∖({v}∪N_G(v)) contains a G-independent
pair, with no upper bound on the ambient codegree. Otherwise
X is a clique in the ambient triangle-free link, so |X|≤2.
It cannot be empty, because the other F-neighbors besides v
would form an independent set with possible F-link edges only
to v, contrary to minimum F-link degree two. If X has size
one or two, then all the other F-neighbors (ambient common
neighbors of b and v) form an independent set C; each member
of C can have at most one F-link neighbor in X (X is an ambient
clique), and at most one other, namely v. The minimum F-link
degree two forces both. So the F-link consists of length-two
paths v–x–a, x∈C,a∈X, and possibly the edge within X.

Fix any good edge 2-coloring of F−b by minimality. The
extension constraints on star edge colors at b forbid both
star variables equal to the color of their respective link
edge. On each two-edge path, if the terminal variables have
the same color t, set the middle to the opposite color t
complement; then the adjacent pair colors always differ.
Thus assign v and every vertex of X the same star color,
opposite the label of the optional edge in X if that edge
exists. Assign each common x the opposite color and extend.
This contradiction proves the general anti-pair lemma.

Consequently adjacent anchors of an F-edge with ambient
codegree d always admit cost at most 24−d−4 (keep the other
anchor plus the independent anti-pair at each). For n62 and
d≥6 this is ≤14, leaving R48 with a surviving protected active
losing at least three neighbors. The published Angeltveit
R(3,10)≤41 transfer of the order-64 proof yields free11
regardless of support. The earlier R55 restricted result is
therefore superseded, though its independent equality proof
remains valid. Similarly n61 excludes ambient codegree≥7 on
any F-edge via D≤13 and R48. At n62 the remaining F-edges
have ambient codegree≤5, and support remains≤35.

If the unresolved Ramsey value were R(3,10)=40, the whole
order-62 inequality would follow: R47 with protected crossing
then gives free11 by the same degree proof (47−1−6=40), and
any order-40 residual gives free10 by the completed H≤12
band. These replace the R48 and R41 gates in the whole
order-63 proof without active-count hypotheses, while all
ambient codegree≥6 on F-edges is excluded above. This is
only a conditional observation, not a claim about the actual
Ramsey value or the unrestricted order-62 case.
