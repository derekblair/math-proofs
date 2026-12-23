# Decoding the finite records

This supplement to the paper describes [the reference implementation](urm_records.py).
It uses disjoint binary unions, single-label replacements and undirected
joins of distinct labels. Its working memory includes vertex identities
and the whole graph. It gives no bound by the number of labels alone.

Supply a covered set and a stream of finite relations on labels, one per
union in left-to-right postorder. The covered set must lie in the support.
At a leaf the corresponding vertex is open exactly when covered. For a
node with support A, maintain the following invariant.

* The label map and edge set describe the subexpression on A.
* The chosen pairs form a matching on covered vertices in A. A pair is
  allowed to be a nonedge until the root.
* The port map is a bijection from occupied labels to the covered
  vertices in A still unmatched, with each key the current label of its
  value. Each consumed relation records exactly the chosen pairs
  separating at its union, oriented from left to right.

**Preservation.** At a union take disjoint copies of the two port maps.
For each entry remove the first key from the left map and the second
from the right map, failing on any missing key. Thus a repeated
coordinate fails, while all removals for a partial bijection with
available keys commute. The removed values give the two endpoints.
They were unmatched, so adding these pairs preserves the matching.
Disjointness of the residual key sets is necessary and sufficient to
combine the remaining maps. No later operation can add a pair internal
to this support, since each later pair crosses two disjoint children
at an ancestor or lies entirely outside the support. Relabeling updates
the keys and fails precisely on a collision among survivors. A join
updates only the graph. These facts prove the invariant by induction.

**Round trip.** Require exact stream consumption, empty root ports and
containment of the chosen pairs in the final edge set. The invariant
then gives a perfect matching on the supplied covered set. Projecting
that matching back to the separating unions recovers every input entry
and no others. Conversely take a matching of final edges whose open
vertices have distinct labels at every node. Encode the covered set
and project each crossing pair at its separating union. Inductively the
child maps contain exactly the endpoints awaiting an outside mate.
Each projection therefore selects the original endpoints, and the
hypothesis excludes every residual or relabeling collision. All root
checks succeed. The same proof before root checks allows extra open
vertices in a partial run.

**Uniqueness.** The decoder alone accepts both perfect matchings of a
four-cycle when represented by two disjoint two-vertex unions with
opposite labels followed by a complete join. A separate test is needed.
[The replay](port-grammar-replay.py) enumerates perfect matchings of
the induced graph for this purpose and separately tests the hereditary
bridge criterion. This finite comparison does not prove Kotzig's theorem.
