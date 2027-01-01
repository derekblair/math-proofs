# The locally Wagner branch at order 64

**Scope.** Let G be K4-free on 64 vertices with maximum degree at most
12. Suppose it has a nonempty subgraph F whose nonisolated links are
all Wagner graphs, and each F edge has exactly the same three common
neighbors in G and in F. Then G has an ambient-free set of size 13.
The only new calculation is a conservative local rooted certificate
with a literal Fano positive control. It does not classify arbitrary
locally Wagner graphs, does not assume a unique cone over an induced
square, and is not a full Lean proof.

1. Take an induced square S in a Wagner link W of p. All squares in
   W are equivalent by rotation of its C8 presentation (checked).
   Retain at each anchor its two neighboring anchors and its match in
   W\S, as in the analytic n53 and n≥65 corrected proofs. Every W\S
   vertex survives. The ordinary square budget is ≤30, or ≤29 if S
   has no other F-cone beyond p; a fourfold G-common neighbor is
   F-common by equality of edge codegrees. If budget≤29, choose 35
   residual vertices including an active vertex; corrected n≥65
   proof's 35-residual lemma gives 9, to which glue 4 anchors.

2. Suppose there is a second cone z. It must be at distance two
   from p: if z belongs to W, its 3 neighbors within W cannot
   include S. Label W by C8+opposite chords and take
   S={0,1,4,5}. For each distance-two vertex y let its nonempty
   mask B(y) subset W encode F-neighbors in W. At each x in B(y),
   y is a nonneighbor of p in link N_F(x); its witness
   N_W(x)∩B(y) is its set of common neighbors with p in that link.
   In literal W, the four nonneighbors of any vertex have four
   distinct witnesses, two of size1 and two of size2. Therefore
   the masks are distinct: duplicates sharing any x would give two
   vertices with identical witness. Each W vertex has two such
   witness incidences of each size, and each W edge belongs to two
   masks (its third common neighbor in F is p; no triangle in W).
   These are the 28 exact coverage constraints. Because each
   x in B has witness size≤2, B(z)=S: adding any other W vertex
   brings the degree of its matched S vertex in W[B] to three.

3. When two different masked vertices share x in W, their pair
   adjacency is constrained by the two witnesses in N_F(x).
   The code computes this relation by taking every bijection of the
   three possible labels of neighbors of p in a Wagner link. If all
   maps compatible with both witnesses give the same adjacency,
   it is forced; if none, the pair is impossible. Likewise a pair
   whose forced adjacency conflicts across shared x is impossible.
   There is no assumption about pairs without a common W vertex.
   Recursively fill a feature of positive remaining demand; at
   each node all still admissible masks containing that feature are
   branched. A completed real cover must extend one such branch.
   This generates exactly 1361 candidate mask sets containing S.

4. Initial pair decisions are those from p, W, the masks and these
   pair relations. Let D_F be the four anchors, p, and all masked
   vertices touching S; every member is deleted under the chosen
   retention. The checker seeks a vertex x outside D_F with at
   least five forced neighbors in D_F, and for each anchor s either
   (i) x-s is an F-edge, or (ii) x-s is a known F-nonedge and a
   forced length-two F-path exists. In (i), x outside D_F implies
   x in W\S and s is its matched anchor, so x is retained. In
   (ii) the path prevents adding an ambient edge x-s: this would
   increase the ambient codegree on that path's edge incident to s.
   Thus the target x is F-active and survives every ambient deletion
   while losing five F-neighbors. Initially 1342 templates pass.

5. For 19 exceptions, whenever a vertex has eight known F-neighbors,
   those are its entire F-link. Intersect the exact list of ALL 2520
   labeled Wagner graphs on these eight slots with known adjacency
   and known nonadjacency; empty intersection rejects the template.
   Force a pair only if all remaining labeled Wagner links agree.
   Iterate until stabilized. Unknown pairs are never treated as
   nonedges. Eighteen cases reject; the last has witnesses losing
   six F-neighbors. This last case is the literal Fano flag graph
   from the public discovery, and the source independently checks
   that the closure equals its literal adjacency on all 21 vertices.
   In particular the search passes a genuine double-cone control.

6. Pick any 34 residual vertices including this x, who still loses
   at least five F-neighbors relative to that 34. If there were no
   ambient-free 9-set, Q=G[R] has Δ≤8. If Q is not edge-2-colorable
   against monochromatic triangles, its own edge-minimal core has
   a nonisolated vertex of degree≥8 by the pinned Bikov link lemma.
   Retain three independent F'-neighbors, delete the anchor and
   other neighbors (at most six), leaving at least 28. Apply pinned
   Palomar induced free8 and glue the anchor. If Q is colorable,
   each of its two colors augmented with ambient lone edges is a
   triangle-free independent-9-free graph on 34, so has minimum
   degree≥6 by R(3,8)=28. At x let ℓ be its ambient lone degree in
   R and f its full F-degree. There are at least 12−2ℓ nonlone
   residual edges incident to x, of which at most 12−f−ℓ can be
   outside F. This forces d_{F[R]}(x)≥f−ℓ≥f−4, contradiction.
   Thus obtain nine ambient-free vertices and glue the four anchors.

Primary Palomar source [Proofs/Twelve.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean);
[McKay–Zhang R(3,8)=28](https://doi.org/10.1002/jgt.3190160111).
The [public locally Wagner census](https://erdosproblemaday.com/day/151-k10-the-core-is-locally-wagner)
is the source for the Fano flag graph construction; the proof
here does not assume completeness or nonarrowing of that census.
Replay in ordinary Python 3:
`python3 square34.py | diff -u square34.log -`.
