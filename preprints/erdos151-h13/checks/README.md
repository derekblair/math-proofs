# Independent finite checks

These are two standalone Python 3 checks. Use `python3 -IB mixed_links.py` and `python3 -IB wagner.py` with assertions enabled. Both generate the objects they inspect. Neither imports code or data from the research dossier. Their conclusions depend on the graph reductions described below. Neither program supplies a Lean axiom.

## Mixed links at order 63

[Mixed proof](../../../research/erdos151-order63-complete/MIXED_FINISH.md) · [Independent enumeration](mixed_links.py)

Deleting the last vertex preserves triangle freedom and the upper degree bound four. From a smaller representative we try each independent neighborhood of at most four vertices with spare degree. We drop a graph if even reaching order ten would leave a degree below two. To identify isomorphic outputs, refine a partition by the number of neighbors in each cell and branch over individualizations in a smallest nonsingleton cell. Equal open neighborhoods allow swapping the corresponding vertices. Taking the minimum adjacency word over the remaining branches gives the same representative for isomorphic inputs. Equal words exhibit an isomorphism.

For a link at b, mark x by its F-codegree with b, which equals its degree in the link. Degrees two, three and four are low, middle and high. The dossier's deletion arguments forbid two configurations.

* Two nonadjacent high marks and a third vertex nonadjacent to both.
* An independent four-set containing a high mark and another high or middle mark, where every pair touches a high mark or has a shared link neighbor. Under the ambient codegree cap and K₄ exclusion, every such pair is also an ambient nonedge.

| Link order | Generated | Passing both tests | Negative deficit |
| ---: | ---: | ---: | ---: |
| 8 | 71 | 44 | 0 |
| 9 | 305 | 122 | 2 |
| 10 | 1,853 | 392 | 0 |

The two negative links each have one high mark and no lows. At orders nine and ten, a link containing a high mark adjacent to three or more lows has deficit strictly greater than the number of such marks. To turn this into the Lean capacity condition one still needs the overlap argument. A source has four middle neighbors at its high mark. At the receiving endpoint their other neighbor sets are nonempty and pairwise disjoint. These sets lie outside the sending mark and its four neighbors because the link is triangle-free. At order eight there are only three available places, which is impossible. At orders nine and ten there are at most five, so at least three sets must be singletons. Each incoming charge thus identifies a distinct high mark with at least three low neighbors. The checked strict bound on their number would then give capacity.

In the balanced links, mark a chosen high vertex in every way. The ten resulting objects give 100 ordered pairs. The dossier identifies a pair with its reversal, giving 55 pairs including self-pairs and 1,320 matchings. Here both orientations are tested. Match the four common vertices in all 24 ways. Reject a pair of middle vertices on either side only when their non-root neighborhoods on the opposite side intersect. Of 2,400 matchings, 64 survive, distributed across four ordered pairs, with one link type. Every surviving matching has exactly one vertex low on both sides. The two low vertices within the surviving link are nonadjacent. The checker compares this link to the specific drawing on page 3.

## Locally Wagner cores

[Order-63 argument](../../../research/erdos151-order63-complete/PROOF.md) · [Rooted square argument](../../../research/erdos151-h13-remaining/SQUARE34.md) · [Independent enumeration](wagner.py)

The dossier credits the [earlier locally Wagner classification](https://erdosproblemaday.com/day/151-k10-the-core-is-locally-wagner). This check uses a distance-two construction. It needs neither a graph-order cutoff nor a uniqueness assertion for a cone over a square.

Choose an active vertex p. Its eight neighbors induce W, the cycle on 0,…,7 with opposite chords. Every vertex y at distance two gives a nonempty mask B of neighbors in W. For x in B, consider the link at x, labeling p by 0. The three W-neighbors of x occupy positions 1, 4 and 7 in some order. Each remaining position has a different set of neighbors among those three positions. Two sets have size one and two have size two. These sets are precisely the possible intersections of B with the W-neighborhood of x. Thus two masked vertices cannot have identical masks.

Exactly 90 masks pass this size test. At each x demand two witnesses of each size. For each of the 12 edges of W demand two masks containing it, since that edge has three common neighbors, one of them p. For each pair of masks intersect the allowable adjacency decisions over their shared positions x, trying all six labelings of the three W-neighbors. Disjoint masks impose no decision. Reject incompatible pairs. At any unmet demand, every completion has a first remaining contributing mask in numerical order. Branch on that mask and remove earlier contributors only from that branch. This gives 4,510 distinct covers.

Keep forced edges and forced nonedges separately. At a vertex with s known neighbors compare their induced partial graph with the first s positions of all 2,520 labeled Wagner graphs. These include every placement because all permutations were used. Discard an empty domain. Otherwise decide only pairs on which all remaining graphs agree. A vertex with eight neighbors is saturated. Repeat to stability.

* **4,505** covers contradict these necessary conditions.
* **Two** have a completely decided graph on 17 vertices, with the eight vertices at distance two each of degree seven. They induce a connected cubic graph which is not Wagner. A further neighbor z of any one of them must lie outside this ball. The edge to z needs three common neighbors, none in W. This forces z adjacent to all three of that vertex's neighbors in the outer layer. By connectedness and the unique missing neighbor at each vertex, z must see the entire outer layer. It would have a non-Wagner link.
* **Three** covers are saturated throughout, giving two labeled graphs on 17 vertices and one on 21. No other vertex can lie in the root component. The supplied binary color strings index edges in lexicographic order. The checker verifies every link, the string length and both colors on every triangle. Each component therefore admits a good coloring. This excludes the locally Wagner alternative for a minimal noncolorable core.

For the order-64 square calculation, a rotation puts the chosen square at positions 0, 1, 4, 5. An additional cone must have mask 51, since no larger admissible mask contains it. There are **1,361** such covers. The deleted core vertices are the square, p and every masked vertex touching the square. A witness outside this set must lose at least five neighbors into it. At each anchor the witness is either a retained neighbor or a forced nonneighbor joined by a known two-edge path. In the second case an ambient edge would violate the assumed equality of ambient and core codegrees on the path. There are 1,342 direct witnesses. Propagation using only saturated links rejects 18 further covers and produces a witness in the last one. The ambient justification of the deletion and the residual transfer are distinct from this finite calculation.
