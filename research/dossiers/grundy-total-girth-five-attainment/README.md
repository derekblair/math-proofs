# Girth-five nonbipartite attainment for Grundy total domination

December 8, 2026. The lower constant 2√2 for C₄-free minimum-degree-two graphs is attained even by connected graphs of girth exactly five. The construction supplies every order N≥11 and its Grundy **total** domination number is known exactly. This does not determine the exact minimum among all nonbipartite graphs at a fixed order. It complements the bipartite results in [draft #378](https://github.com/derekblair/math-proofs/pull/378) and [draft #380](https://github.com/derekblair/math-proofs/pull/380). The parameter uses open neighborhoods as in [Brešar–Henning–Rall](https://arxiv.org/pdf/1601.07525). A bounded search did not locate this exact construction; no priority claim.

## Adding an edge between original vertices

Let H be a simple graph on t original vertices, with no isolates, and let G be its 1-subdivision plus a single edge uv between two distinct original vertices. The new edge joins vertices on the same shore of the subdivision, so a four-cycle containing it would require an old length-three path between two vertices of that shore, which cannot exist. There are no old four-cycles by simplicity. A triangle exists exactly when u,v are adjacent in H; if they are nonadjacent but have a common neighbor in H, the new edge lies on a five-cycle.

For any legal total sequence in G, its edge-vertex selections, considered by themselves, use fresh original vertices. The first of them covers two distinct original endpoints, so there can be at most t−1 edge-vertex selections. If at most t−1 original vertices are selected, this already bounds the whole sequence by 2t−2.

If all t original vertices are selected, the last original vertex cannot use an edge-vertex witness: every incident subdividing vertex has already been hit by its other endpoint. Hence the last is one of u,v, say u, and its fresh witness is v. If the earlier selection of v first covered u, then at least two original vertices were first covered by original selections, leaving at most t−2 for edge-vertex selections. Otherwise u had already been covered by an edge-vertex selection before v. The first edge-vertex selection then occurred before v and before either possible original-to-original domination, so it covered two fresh original vertices. With v reserved for the last original selection, at most t−2 edge-vertex selections are again possible. Thus always γ_gr^t(G)≤2t−2.

If u is adjacent in H to every original other than u,v, equality follows from this explicit legal sequence: select v first, then all other original vertices except u, then u last. Each intermediate original w uses the subdividing vertex on wu as witness, and u uses v. The first selection can use u. Finally select each subdividing vertex on wu for w≠u,v; each newly covers w. This realizes 2t−2 selections and covers every vertex.

## Exact-order construction with odd girth five

Choose the least t≥4 for which t(t+1)/2−1≥N, where N≥11, and choose distinct u,v. Start the simple base H with a Hamilton cycle in which u,v are nonconsecutive. Add every remaining edge from u except uv, making a skeleton with 2t−4 edges and minimum degree two. Fill from the other edges, never adding uv, until H has e=N−t edges. This is feasible: e≤binom(t,2)−1 by choice of t; if t=5 then N≥11 gives e≥6=2t−4; and for t≥6 minimality gives e≥t(t−3)/2≥2t−4. The case t=4 cannot occur for N≥11.

Subdivide all edges and add the original-original edge uv. The graph is connected and retains minimum degree at least two. It is triangle-free because uv was absent in H, has no four-cycle, and has a five-cycle because u is adjacent to every neighbor of v in H. Its exact order is N and its parameter is 2t−2=(2√2+o(1))√N.

For the matching asymptotic lower bound under no bipartite assumption, take the bipartite double cover of any simple C₄-free graph of minimum degree two. It is C₄-free: a projected four-cycle has four distinct vertices, since same-shore opposite vertices project distinctly and adjacent vertices cannot project to the same vertex in a loopless graph. The cover is balanced on 2N vertices and has total Grundy number twice that of the original, by side separation. Applying the balanced bound in #378 gives (2√2−o(1))√N for the original graph. This establishes sharpness in the genuinely nonbipartite girth-five subclass, not a new finite lower bound for that class.

## Exact author replay

Run `node research/dossiers/grundy-total-girth-five-attainment/check.cjs`. A covered-set recursion checks 2,593 added-edge variants of labeled bases through five vertices, 917,268 states, and 1,231 cases meeting the sufficient condition for equality (452 girth-five cases). The order inequalities are checked at all 290 orders 11–300. No Lean or merge claim.
