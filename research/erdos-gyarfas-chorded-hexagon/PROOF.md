# A chorded exceptional hexagon cannot occur in a smallest counterexample

Set D={4,8,16,...}. Let G be a least-order finite simple graph of minimum degree at least three with no simple cycle whose length lies in D. Assume G has a cut vertex c with one rooted block J=G[H ∪ {c}] of order m+1, c its sole degree-two vertex in J, and |G|=2m+1 (the articulation case of [Ducoffe–Dumitru 2609.28594v1, Theorem 2.3](https://arxiv.org/html/2609.28594v1)). The two neighbors a,b of c have degree two in H. Suppose H has the exceptional socket shape: distinct socket vertices x1,x2,y1,y2, with N_H(a)={x1,x2}, N_H(b)={y1,y2}, all sockets cubic in H, and edges between {x1,x2} and {y1,y2} exactly x1y1,x2y2. Then neither x1x2 nor y1y2 is an edge.

By exchange it is enough to exclude x1x2. The simultaneous edge y1y2 would create the four-cycle x1,x2,y2,y1,x1, so is absent. Let F=H−{a,b,x1,x2,y1,y2}. Cubicity gives precisely two edges between F and this six-vertex set, y1q1 and y2q2. Both q's lie in F and q1≠q2, because equality would create y1,b,y2,q1,y1. Every vertex of F has degree at least three in F except possibly q1,q2, which have at least two.

Inside J, between q1 and q2 there are scaffold paths of every length 4–8 with all interior vertices among a,b,c,x1,x2,y1,y2. Their y1-to-y2 portions, successively, are
- y1,b,y2;
- y1,x1,x2,y2;
- y1,x1,a,x2,y2;
- y1,x1,a,c,b,y2;
- y1,x1,x2,a,c,b,y2.

Consequently EVERY simple q1–q2 path of length Q in F has Q+s∉D for each s∈{4,5,6,7,8}. This follows by concatenation, since the interiors are disjoint. No assumption on the parity or particular value of Q is made.

Build a new graph from F by adjoining fresh vertices 0,1,3,4,5,6 and edges
```text
01 03 14 35 36 45 56
q1-0 q1-1 q2-6
```
It is simple, q1 and q2 have recovered their required degrees, and all new vertices have degree three except vertex 4, which has degree two. The part consisting of the fresh vertices and q1 is the graph B on 0…6 with edges 01,02,03,12,14,35,36,45,56 under 2=q1. It has no C4 (each pair has at most one common neighbor) and only seven vertices. The distance spectrum of simple paths from 2 to 6 in B is exactly {3,4,5,6}: their minimum distance is 3, the seven vertices bound the maximum at 6, and actual witnesses of lengths 3,4,5,6 are 2-0-3-6, 2-0-3-5-6, 2-1-4-5-3-6, 2-0-1-4-5-3-6, respectively. Thus the new q1–q2 scaffold paths have lengths 4–7. Every simple cycle of the new graph lies entirely in F, entirely in B, or is a union of a simple q1–q2 path in F and one of these new scaffold paths. This follows from the two interface vertices: the new scaffold has just one edge incident to q2, so any cycle switching parts there must also switch back at q1 and cannot visit q1 twice. All three types avoid D.

The new rooted graph has |F|+6=m vertices and lone degree-two vertex 4, so take two disjoint copies and identify their two copies of vertex 4. The resulting simple graph has minimum degree at least three, no cycle in D (a simple cycle cannot pass between copies through a single articulation), and order 2m−1<|G|. Contradiction.

This eliminates exactly the same-side-chord branch. It leaves the chordless four-arm case; it asserts neither that no exceptional hexagon exists nor that minimal counterexamples are biconnected.
