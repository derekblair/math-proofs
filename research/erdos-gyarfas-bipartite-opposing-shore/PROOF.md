# All-edge witness obligation for a bipartite shore opposite an exceptional cubic Halin shore

**Setting.** G is a finite simple minimum-order counterexample to the Erdős–Gyárfás conjecture over all graphs of minimum degree at least three (not merely the cubic subclass). An exact three-edge cut partitions G into induced shores A and B. A is obtained from a cubic Halin graph by deleting one vertex; the three cuts leave its three exposed, distinct vertices, exactly one per port. Suppose B is bipartite. The existing literal Halin spectra show (i) all three B endpoints must be distinct, even if this is not assumed, and (ii) A has order h∈{3,7,15}. Write x,y,z for the three ports, labeling so the first two pair spectra share their minimum. The minimum A pair path lengths m=(m_xy,m_xz,m_yz) are (1,1,1), (2,2,3), or (3,3,5) respectively; each pair path spectrum is an integer interval.

**All-edge theorem.** Form the graph on the three ports where a pair ij is eligible when B terminal equality in the fixed bipartition is equivalent to m_ij being odd. Then every B edge, and each of the three cut edges on its B side, is on a lifted witness consisting of an eligible simple B port path of length 2^k−1−m_ij, a shortest A port path of length m_ij, and the joins indexed i,j (k≥2). In particular the eligible-pair graph and the subgraph of pairs having actual witnesses have no isolated vertex.

Proof. [Ducoffe–Dumitru, arXiv:2609.28594, Lemma 2.1](https://arxiv.org/html/2609.28594) shows that every edge of a minimum-order counterexample lies on a cycle of length 2^k+1. For clarity, for a triangle-free edge the endpoints have disjoint open neighbor sets outside the edge, so contracting it maintains minimum degree at least three. A dyadic cycle in the smaller graph cannot exist unchanged in G; it must traverse the contracted label using edges from opposite preimages, so its expansion has length 2^k+1 and uses that edge. The possible triangle case is immaterial: no attachment edge belongs to a triangle, since a crossed cycle uses exactly two cut edges and its path on each side between distinct ports has length at least one. No edge of B belongs to an entirely internal triangle either by bipartiteness. Thus its odd witness has k≥2 and cannot remain wholly in B. The number of cut edges in a crossing simple cycle is positive and even, so exactly two. Let s denote its A path length. If s>m_ij there is a length-(s−1) A path by contiguity of the spectrum. Replace the entire A segment with that path: disjoint shore supports and the same attachment endpoints give a simple cycle of length 2^k, a contradiction. Therefore s=m_ij, and the length equation gives the asserted B length. This path is even exactly when m_ij is odd. For a witness to any fixed cut edge the eligible pair includes its port. For a witness to a B edge the B segment contains that exact edge, proving edge cover.

**Color and degree consequences.** At h=3/15 all port colors coincide, since any lone color would be isolated in the eligible graph. At h=7 exactly x has the opposite color to y,z: if all colors coincide, x is isolated; if y is lone then z is isolated, and if z is lone then y is isolated. When x is lone every pair is eligible, but the witness graph is not asserted to be complete. In particular, if globally order-minimal G is also cubic, h=7 cannot occur. In this situation equality of degree sums in the two B color classes gives 3(|B_0|−|B_1|)=k_0−k_1, where k_i counts B ports in B_i and k_0+k_1=3. Thus only monochromatic is possible for cubic G. More generally if s_i=Σ_{w∈B_i}(deg_G(w)−3), equality of B degree sums gives 3(|B_0|−|B_1|)+s_0−s_1=k_0−k_1. Therefore at h=7 the B surplus signed difference is ±1 mod 3 and in particular B contains a vertex of full degree at least 4.

**Biconnectivity and 2-cut consequence.** In fact for this part the Halin structure and all-edge theorem are unnecessary: let B be a proper bipartite induced shore of an unrestricted minimum-order counterexample G, with exactly three possible degree-deficient vertices (“ports”) in B, all others degree at least three, and all B vertices degree at least two. As here assume B has ≥3 vertices. The earlier two-defect theorem applies even when the two deficient vertices have degree zero or one: any finite simple bipartite C4-free graph of order ≥3 with ≤2 vertices of degree less than three has a nonempty simple minimum-degree-three competitor of at most the same order, every even cycle length inherited from the input. This is the fully leaf/isolated-pruning version from the prior formalization. Consequently no proper smaller-order subgraph of G can satisfy the theorem's bipartite input conditions, connected or not.

- If B disconnected, some component contains at most one port by the pigeonhole principle. This component has at least three vertices since it inherits minimum degree two. It supplies a forbidden bipartite input.
- If v is an articulation of B, some component C of B−v contains at most one port (not counting v, if v is a port). Include v. Every vertex of C keeps its degree from B, since no other component has edges into C; only the at most one port in C and v can be deficient. C cannot have size one because a sole vertex would have only possible neighbor v in the simple B and would violate minimum degree two. C∪{v} therefore has at least three vertices and is a forbidden input regardless of degree at v. Thus B is biconnected.
- For distinct u,v, if any component C of B−{u,v} contains no port, its induced graph on C∪{u,v}, optionally omitting uv, has order ≥3, retains all B degrees inside C, and has at most two deficient vertices, namely u,v, regardless of their inherited degree (degree zero and one are explicitly allowed). Thus every component of B−{u,v} contains a port not among the separator vertices. A two-separator has at most three components, at most two if it contains one port, and cannot contain two ports. Furthermore any component containing exactly one port has at most two neighbors at each of the separator vertices (the uv edge excluded): otherwise that separator vertex is not deficient and the same test leaves only the interior port and the other separator potentially deficient. These are necessary restrictions, not a proof B is 3-connected.
All applications are strictly smaller than ambient G because their vertex sets lie inside B and A is nonempty. Bipartiteness and C4-free are inherited by the chosen subgraph. No minimum-order assertion within bipartite graphs or within cubic graphs is used.

**Exact limitation of path-only forcing.** The monochromatic h=15 list of edge-cover and existence witnesses is not alone contradictory. On the port set x,y,z use the internally private even-length subdivided paths xy={14,90}, xz={14,32,46}, yz={14,46}. Every segment belongs to one of the appropriate two-segment DD paths: combining a 14 with a 46 gives a path of length 60=64−4 with endpoint pair xy or xz, and combining the 32 (xz) with the 90 (xy) gives length 122=128−6 between y,z. Each individual 14 is a direct 16−2 witness avoiding the third port, and the direct 32 is an unshifted dyadic witness. Exact replay `covered-arms.js` exhausts 23 port paths and 17 simple cycles in the weighted three-label representation (parallel segments represent disjoint subdivided paths). No internal cycle is dyadic and no pair path hits a forbidden Halin interval when joined; all seven segments are covered. The literal subdivisions have 252 vertices. **They have degree-two ordinary vertices; this is not a minimum-degree-three opposing shore, a counterexample, or a proof that the structural class cannot be further excluded.** No Lean claim is made for these application theorems; only the earlier repair input is formalized.

### Self-contained two-defect repair used for connectivity

Start with a bipartite C4-free graph of order at least three with at
most two vertices of degree less than three. Delete isolated vertices
and leaves repeatedly. Deleting a leaf can make only its unique
neighbor newly deficient, so the invariant remains. The order cannot
drop from three to two along this process: every bipartite graph of
order three has three deficient vertices. Hence the surviving graph
has minimum degree two and at most two degree-two vertices.

* With one deficient vertex, add an edge from it to another vertex of
  its color. Such a vertex exists because its neighbor has degree at
  least three. With two deficient vertices of the same color, add the
  edge between them. In either case an even cycle cannot use the unique
  new monochromatic edge.
* If the two deficient vertices have opposite colors and are
  nonadjacent, identify them. They have no common neighbors. The
  merged vertex has degree four. An even cycle either lifts unchanged
  or splits into a path of even length with opposite-color endpoints
  in the original bipartite graph; the latter is impossible.
* If the two deficient vertices x,y are opposite-color neighbors,
  let a,b be their respective other neighbors. They are distinct and
  opposite-colored, with no common neighbor. They are not adjacent:
  otherwise a,x,y,b would form a C4. Delete x,y and identify a,b.
  Their old degrees were at least three, so the merged degree is
  at least four after losing the two edges to x,y. The other degrees
  do not decrease. The same split-path parity argument lifts every
  even cycle unchanged to the graph before the merge, hence to the
  input.

This proves the inherited-even-length claim without assuming the
deficient vertices have strictly positive degree or that the
starting graph is connected. The appendix is a mathematical proof,
not an extra Lean verification claim.
