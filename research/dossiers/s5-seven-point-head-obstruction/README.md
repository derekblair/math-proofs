# Seven points suffice to defeat an S5 head-only test

December 8, 2026. This is a small exact obstruction to a proposed shortcut for Regime 3, stem one, of the width-three 1/3–2/3 problem. It is not a counterexample to the conjecture or to a result claimed by the [working paper](https://airr.science/papers/ARR-2026-0PQH1RMQ6R8MGBR6/versions/v1/). A targeted December 8 search found no matching minimality or role-preserving classification, but priority is not established.

Label the exactly two minima u=0,c=1. The u-only ideal, excluding u itself, has exactly two minimal elements a=2,b=3. Consider the four local comparisons c<u, a<c, b<c, b<a. The proposed shortcut would force at least one of their probabilities to be at least 1/3. It already fails at order seven.

| Predecessor bit masks by vertex | Extensions | c<u | a<c | b<c | b<a |
|---|---:|---:|---:|---:|---:|
| 0,0,1,1,3,5,23 | 79 | 25 | 24 | 14 | 23 |
| 0,0,1,1,3,7,39 | 62 | 20 | 18 | 10 | 17 |

The final four columns are numerators. Both posets have width three and u below every vertex except c. In the second witness the u-only ideal consists of a,b alone; equivalently its nonredundant edges are u<a, u<b, u<4, c<4, a<5, c<5, 5<6. The balanced pairs in that witness are (3,4), (3,5), (4,5) with forward counts 36,34,28 out of 62. In the first witness the balanced pairs are (3,4), (3,5), (5,6) with counts 37,51,51 out of 79. So these examples invalidate only the local four-comparison test, not the full conjecture.

## Exhaustiveness

Fix the four labeled roles. Every eligible poset has a linear extension starting u,c,a,b: the two heads have no predecessor except u, by their defining minimality in the u-only ideal. Give any remaining vertices increasing labels in that extension. For every next vertex choose each nonempty downset of earlier vertices as the complete strict predecessor set, requiring at least one of the original minima in that set. If the choice contains u but not c, require at least one of the two heads (to avoid a third head). The optional stronger test excludes all such choices, so a,b are the entire u-only ideal. The downset check makes all generated masks transitive, and every poset with the named roles appears. Reject any four-element antichain and enumerate all legal extensions literally. The oracle uses only integer counts and tests three times each minority numerator against the total.

There are 1, 8, 82, 1,046 width-at-most-three masks at orders 4, 5, 6, 7 respectively. Passing mask counts are 0, 0, 0, 6. Under the stronger exactly-two-vertex restriction the corresponding eligible counts are 1, 5, 35, 329 and pass counts 0, 0, 0, 3. Among the six passing labeled orders, three differ only by reordering the three unrestricted labels of the first row, and three by reordering those of the second. The distinct u-only ideal sizes distinguish the two role-preserving types. Thus order seven is minimal for either version, and at that order there are exactly two role-preserving types under the general hypotheses.

Run `node research/dossiers/s5-seven-point-head-obstruction/check.cjs` from the repository root. The author replay is exact arithmetic; independent written review and Lean are still pending. No claim about priority, the working paper's taxonomy, or nonlocal sufficiency.
