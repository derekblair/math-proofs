# Bipartite exterior in the chordless four-distinct-joint case

Write D={4,8,16,...}. Let G be an unrestricted least-order dyadic-free graph of minimum degree at least three. In the articulation setup of [Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1), let H be one of the two equal m-vertex shores at cut vertex c (so |G|=2m+1). Consider the exceptional terminal configuration after the chord and shared-neighbor exclusions: H has the chordless hexagon a–x1–y1–b–y2–x2–a, all four socket vertices xi,yi are cubic, and no socket arm reaches c. The root c is adjacent to a,b in this leaf. The four distinct outside neighbors p,q,r,s of x1,x2,y1,y2 respectively lie in F=H−{a,b,x1,x2,y1,y2}. Thus the only four edges from the hexagon to F are x1p,x2q,y1r,y2s. This note treats the additional case that F is bipartite; its main comparator actually only needs all simple paths between distinct joints to be even.

## 1. All joints are cubic, and the bipartite exterior is biconnected

Use the bipartite deficit-repair lemma with the following self-contained proof: a non-singleton dyadic-free bipartite graph K with total deficit ∑max(3−d(v),0)≤3 yields an unrestricted dyadic-free graph of minimum degree three on at most 2|K|−1 vertices. Indeed a forest of order n≥2 has deficit at least n+2≥4. Prune leaves/isolates, reducing deficit, to a nonempty 2-core with at most three degree-two vertices. Zero defects need no surgery, one is repaired by identifying the deficient vertices in two copies, two of the same color are joined by a new edge, and two of opposite colors are repaired by identifying one deficient pair across two copies and linking the other pair by an edge. In the latter move, each new cycle uses one odd terminal path from each copy plus the linking edge, so is odd. With three defects, join a same-color pair first then use the one-defect repair. A same-color edge is absent in the bipartite graph and creates only odd cycles. All repairs keep the graph simple, the size bound holds, and identification at a single vertex adds no cycles when there is no linking edge.

Only the four joints can have degree two in F, and each loses exactly one edge from its degree in G. F itself is dyadic-free and |F|=m−6< m. If any joint is not cubic in G, then F has total deficit at most three and the lemma gives a strictly smaller counterexample. Hence all four joints are cubic. F is connected: any component in a disconnected F with at most two of the joints (choose a component minimizing their count) has at most two deficits and at least two vertices since δ(F)≥2. Similarly, a bridge of F would leave a side with at most two joints, at most one extra degree unit lost, and at least two vertices, again contradicting the lemma. If F has a cut vertex t, choose a component C of F−t containing at most two joints, and take F[C∪{t}]. Every vertex other than t retains its full F degree. The absence of a bridge entails that t has at least two neighbors in C. Thus this bipartite subgraph has at most three deficits total and at least two vertices, which is impossible. Hence F is biconnected.

## 2. Same-color joints force a disjoint matched witness

Assume all p,q,r,s are in a single bipartition class of F. Then every path between distinct joints in F is even. Replace the seven old scaffold vertices a,b,c,x1,x2,y1,y2 by two vertex-disjoint triangles and join one designated apex of each triangle by a bridge. The other two vertices of the first triangle get one new edge each to p,q, and those of the second to r,s. All six triangle vertices have degree three, and each joint regains the edge it lost. This graph is simple, of minimum degree at least three and order |F|+6=m<|G|. Its new scaffold has only triangles as local cycles. In the entire graph the bridge can of course belong to a cycle via F; it is a bridge only within the scaffold.

A simple crossing cycle switches between F and scaffold a positive even number of times. The four joints are distinct and switches in a simple cycle cannot repeat, so there are two or four. Each joint is a leaf in the old and new scaffold graphs taken separately from F, so no unused joint can occur internally on a scaffold path. In the four-switch case the two F paths must be vertex-disjoint, including endpoints outside their own pair; all claimed lifted old cycles therefore remain simple. Use the following exact length checks, verified by the standalone replay:

| F excursion pair | Old one-excursion scaffold offsets | New offsets |
| --- | --- | --- |
| pq or rs | {4,6,7} | {3,4} |
| pr or qs (matched) | {3,6,7} | {5,6,7} |
| ps or qr (unmatched) | {5,6,8} | {5,6,7} |

Every F path is even. Hence no new odd offset yields a dyadic cycle; all displayed new even offsets already occur as old scaffold paths, so such an old dyadic cycle would contradict the starting hypothesis.

For four switches, the two new scaffold segments must be contained in their separate triangles: two cross-triangle segments would both use the unique scaffold bridge and are not vertex-disjoint. Thus local pairing is pq|rs, and the exterior pairing is either matched pr|qs or unmatched ps|qr. New total scaffold lengths are {6,7,8}, while exact old totals by exterior pairing are:
- pq|rs: {6,9};
- pr|qs: {8};
- ps|qr: {6,8,9}.

The two F paths still have even lengths. Offset 7 is irrelevant, offset 8 is old in both relevant pairings, and offset 6 is old for unmatched exterior pairing. As a smaller minimum-degree-three graph must contain a dyadic cycle, there are therefore two **actual vertex-disjoint** simple F paths R:p→r and S:q→s with |R|+|S|+6∈D.

No use of the extra premise excluding D+1 old terminal paths is needed for this comparator. The replay does independently check that adding old terminal-obstruction offsets, expressly excluding c from a–b walks, does not enlarge the four-switch offset sets. This is a necessary witness in the all-four-same-color bipartite case, not a contradiction and not a proof that the exterior must be bipartite.
