# Exhaustive order-14 maximum opposite degree at most one: enumeration principles

For an oriented tree, the eligible degree of a marked leaf is the number of its parent's neighbors pointing opposite to the leaf edge. At order fourteen, if all eligible degrees are at most one, all leaves at any fixed parent must have the same sign. Otherwise the two opposite leaf signs imply that both total indegree and total outdegree of that parent are at most one. With two neighboring leaves and no other neighbor it would be the center of the entire three-vertex tree, impossible here.

Therefore for each underlying unordered unrooted tree on fourteen vertices, choose just one orientation bit per nonempty leaf group and one per internal edge. At any parent with a leaf group, at most one internal arc is allowed to oppose the leaf direction. This local condition is necessary and sufficient for maximum eligible degree at most one; its exact maximum is zero or one according to whether any parent attains an opposing internal arc. The recursive orientation generator prunes a partial assignment only when a count already exceeds one. Fixing the first leaf group's sign loses no global-reversal orbit, and a canonical oriented (centers, both signs) key within each underlying tree removes duplicates. Different underlying trees cannot become isomorphic by orienting. The undirected rooted multiset roster is exhaustive and independently verified by the integer coefficient recurrence; unrooted canonicalizing at tree centers leaves exactly 3,159 underlying shapes.

## Independent count of all oriented order-fourteen classes

Let R_n be the number of rooted oriented tree types before quotienting by reversal. The signed rooted-child multiset decomposition gives R_1=1 and R_n=[z^(n−1)] product_(1≤k<n)(1−z^k)^(-2R_k). This is a finite exact integer recurrence through n=14.

Let T_n denote the corresponding unrooted oriented count. A distinguished ordinary edge has a source and a target, so the edge-rooted oriented count E_n is sum R_i R_(n−i). A distinguished **ordered** edge adds an ordering independent of the arc; it has 2E_n classes. The center bijection gives R_n+E_n=T_n+2E_n: a central vertex or central edge mark gives the unrooted tree, whichever center type exists. A noncentral vertex mark maps to the first edge on the route toward the center, ordered from that vertex toward the center; the two vertex marks adjacent to an edge center map to the two orderings of the central edge. A noncentral edge mark maps to the same edge ordered away from the center. These possibilities are disjoint and invertible, preserve orientation, and cover all mark types. Hence T_n=R_n−E_n.

At even n=14, a self-dual orientation cannot have a single center: reversal fixing that center pairs its child branches by opposite edge sign and matched dual type, giving an odd number of total vertices. With an edge center, an isomorphism to the reversal must swap the endpoints, because the central arc changes direction. Its two rooted halves must therefore be dual and equal in size. Conversely any order-seven rooted oriented half joined (from its root to the root of its dual copy) produces a self-dual tree with central edge. Choosing the source-side rooted type gives a bijection and therefore precisely R_7 self-duals. Burnside for the two-element reversal action gives:
```
R_14 = 132856766
T_14 = 10598452
self-duals = 2058
(T_14 + self-duals)/2 = 5300255
```
The higher-degree packets certify disjoint 3,524,628 classes of maximum eligible degree at least two. Subtraction predicts 1,775,627 classes of maximum at most one. The explicit grouped orientation enumeration independently checks that number; it does not use it to suppress classes. None of these counting arguments itself establishes tournament unavoidability.
