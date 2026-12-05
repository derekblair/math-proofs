# Independent orientation inventory for the next Sumner orders

The degree of a leaf is the number of arcs at its parent pointing in the direction opposite to that leaf edge. Count by the maximum over the leaves. For a bound \(g\), keep only trees whose maximum is at most \(g\).

## Counting without constructing the roster

A rooted branch sees one edge from its root to an external parent. A branch state records whether that parent is itself a leaf. By simultaneous reversal the numbers of branch types for either sign of this edge are equal. A branch root with children is nonleaf, so every child branch sees a nonleaf parent. For one orientation of child edges, count multisets by total vertices, number of children, and whether a child of order one occurs. A selection of \(j\) equal-size children from \(c\) rooted types has \(\binom{c+j-1}{j}\) choices. Combine a forest for each edge direction, add the parent edge and its known leaf flag if present, and check that any leaf in one direction has opposite degree at most \(g\).

For an ordinary vertex root, two or more children see a nonleaf parent. A single child sees a leaf parent. The root itself then has only one edge and satisfies the gate. For an oriented edge root, the two branches at its ends independently see a leaf parent exactly when the opposite branch has order one. Their signs are fixed by their roles as tail and head of the central edge.

If \(R_g(n)\) and \(E_g(n)\) count vertex- and edge-rooted ordinary oriented trees, tree dissymmetry gives \(R_g(n)-E_g(n)\) unrooted classes before identifying reversal. To see why, the center induces an equivariant correspondence between noncentral roots and incidences of one vertex with one edge. An edge has two distinct incidence-rooted roles, tail and head, giving \(2E_g(n)\) incidence classes. The correspondence respects reversal and the degree gate.

To count reversal-fixed classes, a rooted vertex has reversal-paired child forests. Choosing the forest in one sign determines the other by reversing all arcs. For \(n>1\) its child count is even and there is no external parent. An edge-rooted reversal-fixed tree consists of a branch and its reverse in the opposite role. A reversal-fixed vertex–edge incidence is impossible, because reversal swaps the distinguished vertex's role as tail or head. Therefore the fixed-class count is the sum of the vertex-rooted and edge-rooted fixed counts. Burnside then divides the sum of the unrooted count and the fixed count by two. Subtract consecutive gates to obtain the exact sectors.

The recurrence uses only integer multiset coefficients and does not enumerate order-15 or order-16 classes. It is independent of the existing canonical stream. As controls it agrees with literal generation by all rooted signed words and full rerooting at every order through 8, all published order-14 sectors, and the known unrestricted rooted, oriented unrooted, and self-converse totals through order 18.

| Maximum leaf-opposite degree | Order 14 | Order 15 | Order 16 |
|---|---:|---:|---:|
| 0 | 66,111 | 230,493 | 813,924 |
| 1 | 1,709,516 | 7,490,941 | 33,163,852 |
| 2 | 2,320,706 | 11,284,010 | 55,230,109 |
| 3 | 934,541 | 4,735,574 | 24,133,004 |
| 4 or higher | 269,381 | 1,378,536 | 7,100,187 |
| All classes | 5,300,255 | 25,119,554 | 120,441,076 |

The standalone replay is `node inventory.js`. It prints all exact sectors through order 18 with BigInt. Unrestricted published cross-checks are [oriented rooted trees](https://oeis.org/A000151), [oriented unrooted trees](https://oeis.org/A000238), and [self-converse oriented trees](https://oeis.org/A007748). The initial oriented-tree enumeration appears in [Harary and Palmer, Another enumeration of trees](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7E659873D52E11E12376B52B44E7F5C8/S0008414X00052421a.pdf/another-enumeration-of-trees.pdf).
