# Order 62, support 29: complete exclusion of the two degree-ten profile

Assume G is K4-free of order 62 and maximum degree at most 12, and has no free 13-set, meaning a set containing neither a G-triangle nor an edge of G lying in no G-triangle. Let F be an edge-minimal triangle-Ramsey subgraph with support 29 and with exactly two vertices e,f of F-degree ten; all other active vertices have F-degree eight. The surplus profile (2,2) is impossible. This is not a closure of other support-29 profiles, other support sizes, order 62, or the full conjecture. No Lean claim.

The present proof excludes p=4, where p is the number of common ordinary vertices high to both exceptions; it is written and needs no new ambient atlas computation. The exact supporting control verifies only the four-vertex combinatorics and scalar bound. Combine it with the frozen [p≤4 reduction](https://github.com/derekblair/math-proofs/pull/179) (manifest SHA (77e157e9e9dae04dc1c7e0795d166c29882317d9bfdff4dd5cf01424ff3191a5)) and the separately frozen p=3 exclusion (manifest SHA (3b53a9109e4d31b7c51bf7738cb0ef674dfa0d286f4ac2a4df27b236c4af920f)). Those supply the exact finite prerequisites; the earlier two-exception bridge proof excludes p≤2. This proof does not use the withdrawn Wagner-cone uniqueness; the Fano flag counterexample is unaffected.

## Inherited facts

Use the [support-29 local sieve](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md), the [small overlap proof](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-surplus-two/PROOF.md) and its [degree-independent two-exception transfer](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-nine-eleven-pair/PROOF.md#common-bridge-reduction). A high edge has F-codegree four, and its G-codegree is also four (the order-62 prior ambient bound for F-edges). The exceptional vertices are nonadjacent even in G: if ef were a G-edge, any p-vertex would make a new G-triangle on its high edge to e, unless ef was already in F, excluded by the two-exception bridge proof.

Write P for the vertices high to both e,f, C=N_F(e)∩N_F(f), c=|C|, and D=e(F[P]). We use the following bridge facts. Every x∈P has exactly two neighbors in C and two in each of the e- and f-exclusive F sides, besides e,f. Here the two C-neighbors are its two low bridge targets, arising as common low slots of the two high slots in its ordinary link. Two outgoing bridges from distinct P vertices cannot have the same endpoint in C−P: its two low slots would be twins with e,f as common high slots, implying that endpoint belongs to P. Thus c≥3p−2D, F[P] has maximum degree two, and c≤8 from the two exclusive slots. The graphs induced by neighborhoods in G are triangle-free.

## Local adjacent-anchor cut

Suppose s,t∈P are distinct and nonadjacent in F, t has two neighbors in F[P], and in the e chart the following quantity is at most one:
~~~
|N_F(t) ∩ (P \ N_F(s))|  +  |X_t \ X_s|.
~~~
Here X_x=N_F(x)∩(N_F(e)\C) is the pair of e-exclusive slots of x. Since t's two C-neighbors both belong to P, the displayed quantity counts its neighbors in the e anti-to-s F pool
~~~
U=N_F(e) \ ({s} ∪ N_G(s)).
~~~
Indeed the high edge es has no additional G-common neighbors: precisely its F-common neighbors in C and X_s are removed, leaving |U|=10−1−4=5. The assumption s,t nonadjacent in F puts t in U, since otherwise es would have an additional G-common neighbor or t would have belonged to its F-common set. The same saturation on et means t has **no extra G-link adjacencies** in U beyond those counted in the display. Hence at least three of the other four vertices in U are nonadjacent to t in G. Choose two mutually nonadjacent among those three (the e-link is triangle-free). Together with t they are three independent anti-neighbors at e, and all their spokes to e are nonlone since they belong to F.

At anchor s choose its two f-exclusive F neighbors as the other anti-neighbor pair. They are independent in G: both are joined to s and f, and if adjacent would make a K4 on those four vertices (sf∈F). They are not G-adjacent to e because the high edge es is saturated and its four known F-common neighbors include only the C endpoints and the e-exclusive pair. They have nonlone spokes to s. The independent sets on the two sides are disjoint and anti to the other anchor, so after removing both anchors and all other neighbors of either, at most
~~~
d_G(e)+d_G(s)−codeg_G(e,s)−(3+2) ≤ 12+12−4−5=15
~~~
vertices are removed. Retain all five wings and pad the deletion if needed to obtain a 47-vertex residual. A free 11-set in it would extend by both e,s: all retained neighbors at each anchor are independent and joined by nonlone spokes; the anchor edge is itself nonlone and has no retained common neighbor. Extra edges between the two wings cannot create a triangle containing an anchor because they are anti to the other side.

For completeness the [protected-wing R47 argument](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-62-r47-tight/PROOF.md) works with three retained anti-neighbors on one side just as it does with pairs. If there is no free 11-set, the residual graph must have maximum degree at most ten, since every open neighborhood is free. The pinned noncolorable R47 theorem (and its independently checked seven-slot input) then gives a free 11-set unless the residual has a good edge two-coloring. In the latter case, add every ambient lone edge to each color. Both augmented graphs are triangle-free with independence at most ten. [Angeltveit's R(3,10)≤41](https://doi.org/10.37236/12936) forces both minimum degrees to be at least six, by adjoining any vertex of degree at most five to an independent ten-set of its 41 or more nonneighbors. Thus every residual vertex has combined augmented degree at least twelve. But t loses e and all four G-common neighbors of e,t, because the wing at e is independent. Its residual degree is at most 7, and its residual ambient-lone degree at most 4 because d_F(t)=8 and all its F-edges are nonlone in G. Combined degree at most 11 contradicts the required twelve. The adjacent-anchor criterion is therefore an exclusion.

## Four common high vertices force this cut

Assume p=4. If D≤1 then 12−2D>8 contradicts the bounds on c. If D=2, c=8 and there are two exclusive slots on either side. Since there are eight incidences from the four P vertices into each side, both slots must see all four P vertices, which is impossible: their P neighborhoods must be independent in the triangle-free e-link and there is a P edge.

If D=3, then F[P] is a path 1–2–3–4. In this path the maximum independent set has size two. Counting the eight incidences into a side shows that 10−c≥4; also c≥6, hence c=6. All four side slots see an independent P pair, one of {1,3}, {1,4}, {2,4}. Vertex 3 needs two, and only occurs in {1,3}, so there are two slots of that pair. Similarly there are two slots of {2,4} from vertex 2; this exhausts all four. Choose s=1,t=3. Then X_t=X_s, and only one of t's two path neighbors is not adjacent to s. The adjacent-anchor criterion applies.

Finally D=4 means F[P] is a 4-cycle. At either side the four exclusive pair sets contribute eight slots with multiplicity into at most six actual slots. Adjacent P vertices cannot share a slot, because that would be a triangle in the e-link. Thus two opposite vertices s,t share a slot. Their P-neighbor sets coincide, and |X_t\X_s|≤1. Criterion applies again. These cover all D≤4 by the maximum degree-two restriction. This excludes p=4 and completes only the combined (2,2) degree profile.

## Replay

Run node control.js and compare REPLAY.log. This finite four-vertex check is independent of the larger local atlas, but this proof still imports the established bridge facts and the actual Ramsey bound. It is not a formalization of the ambient graph proof.
