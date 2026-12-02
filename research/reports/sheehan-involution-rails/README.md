# Involution and skew-involution matched rails

This addresses a local second cover, not unrestricted Sheehan. The reference cover is the original two rails; the new cover has the same four terminal vertices, with possibly a different pairing.

## Independent check of the involution subclasses

Let the ladder have rails A and B on indices 0 through m−1 (m≥2), and rung i from A_i to B_{p(i)}, where p is an involution. Rail-swap is an automorphism. Its quotient has the index path and one chord {i,p(i)} for each nontrivial pair of p; drop fixed-point loops. Treat chords distinct from rail edges. Each quotient Hamilton path with endpoints 0 and m−1 lifts along the two fibers: use both copies of a rail edge within their respective rails, and both rungs of a chord across the rails. Each lifted component visits precisely one vertex over each quotient vertex. They are disjoint, jointly spanning, and end at the four terminals. A path using a chord lifts differently from the reference. Fixed endpoints may be deleted and later restored at both rail tails; the remaining permutation cannot mix with deleted positions. An empty reduced instance means identity and has the direct adjacent 2-switch. A consecutive transposition anywhere gives the same direct switch. Thus in the parity proof we may assume a simple quotient, no fixed endpoints, and at least two vertices.

Close the quotient path by adding a fresh vertex f adjacent only to both ends. For a fixed directed start edge st, form the undirected rotation graph whose vertices are Hamilton paths beginning with s,t. From a path v_0=s,v_1=t,…,v_l, each remaining neighbor v_i of v_l other than its predecessor and v_0 defines the rotation keeping prefix v_0,…,v_i and reversing the suffix. Here i≥1, so it preserves the first edge. These rotations are mutually invertible and distinct, giving degree deg(v_l)−1−1[v_l adjacent to s]. If every possible endpoint v_l has odd degree, paths that can close to a Hamilton cycle are exactly the odd-degree vertices of the rotation graph; hence their number is even. Closing paths are in bijection with Hamilton cycles using st, oriented from that directed edge. In our instances the added vertex forces use of both closure edges, so deleting f gives distinct second quotient paths.

* If the reduced p has no fixed points, every original vertex is cubic after closure. Start f→0; all possible last vertices are original cubic vertices.
* If the reduced p has exactly one fixed point and every nonfixed label flips index parity, the quotient is bipartite. Because its remaining labels pair opposite colors, the single fixed label is in the larger color class, the even class, which contains both endpoints. The fresh vertex balances the two classes. Start 0→f: any last vertex is odd-colored, so it is neither the even-colored fixed label nor f (which is already second), and it is cubic.

In both cases the reference provides one closing path, making the even positive count at least two. The proof only requires the parity-flip guard on the trimmed permutation; index translation preserves parity differences. A singleton trimmed center arises only for identity (the strip procedure may simply delete it). The portable audit `python3 sheehan-involution-replay.py` enumerates small involutions and explicitly finds an alternate edge-labeled quotient path in each of the two cases, treating identity separately. These facts concern a restricted alternate cover, not the unrestricted Sheehan conjecture or the Klee “good” cross-pair property.

The same statements apply when reversing the order of B makes p
an involution: reversing a rail changes neither the graph nor the
set of terminal vertices. This proof uses a rooted version of
[Thomason's odd-degree parity method](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf)
proved above by rotations, not the four-degree-two bipartite
argument from the other supplement. It does not prove the general
matched-rail statement. The infinite-family lifting and rotation
arguments are written proofs, not a full Lean formalization.
