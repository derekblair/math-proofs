# Order 12: excluding every order-11-symmetric derived 1-factorization

**Result.** No elation semibiplane with the order-12 parameters has a row
whose derived 1-factorization of K12 admits an order-11 vertex permutation.
The result is unsigned, so rules out this subclass before attempting
2-sheet lifts. The order-11 automorphism is of the derived edge partition,
not assumed to extend to any incidence or projective-plane automorphism.
It is not an exclusion of all involutory order-12 planes or of
Erdős #723 order 12.

## Complete-graph model

Let Q be the unsigned quotient of the involution, described by
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
It has 12 row classes and 12 column classes of size 6, with 6×6 permutation
blocks, and same-class pairs of rows (or columns) meet in 0 entries,
different-class pairs in 2. An involution of a hypothetical order-12
projective plane is an elation since case distinctions exclude homologies
in even order and Baer involutions in nonsquare order.

Fix a row r and identify the other five rows in its class as anchors.
The 12 columns through r are indexed by their column classes; any two
share a unique non-r row. Each row outside r's class shares two columns
with r, so these 66 rows identify bijectively with the edges of K12 on
the 12 column-class labels. The other 11 row classes partition the edge
rows into perfect matchings: in each such class every column through r meets
a unique row. Call this the derived 1-factorization; its matching indices
are colors.

Each remaining column of class j meets exactly one anchor a and its other
11 rows form a spanning 2-factor F[j,a] of K12−j. This follows because
each root column of class k≠j shares two edge rows with it. The five
factors of a fixed j partition K12−j, and each is rainbow, with one edge
of each matching color, by the permutation blocks. For j≠k, the common
anchor appears exactly when a=b, so
|F[j,a] ∩ F[k,b]| = 1 if a=b, and 2 otherwise.
Consequently any two unordered partitions from different deleted vertices
must have a 5×5 intersection table with each row and column a rearrangement
of (1,2,2,2,2). This test only forgets possible agreement between the
bijections for different class pairs, so rejecting a triangle by the
pair test is sufficient.

## Completeness of the order-11 starter list

A nontrivial order-11 permutation has a fixed vertex ∞ and one cycle of
11 vertices, identified with Z/11 so the action is t↦t+1. No invariant
matching exists: the mate of ∞ would be a second fixed vertex. Hence the
11 matchings are one orbit. The one matching containing ∞0 includes a
pairing of vertices 1,…,10. For each distance d in {1,…,5}, the 11
unordered edges of distance d form a single orbit. The 11 translated
matchings partition the graph iff the five edges of the pairing use
each distance exactly once. Multipliers x↦a x for 1≤a≤10 preserve ∞
and send these translated matchings to an isomorphic factorization.
The 945 pairings give 25 valid starters and five multiplier orbits.
The known count from [Dinitz, Garnick and McKay, Table 1](https://cs.anu.edu.au/~Brendan.McKay/papers/garnick.pdf)
agrees: two factorizations of aut-group order 11 and one each of orders
55, 110 and 660. Our enumeration does not require their complete
classification of all factorizations of K12.

## Exact computations

For each orbit representative and j=0:
* Choose one edge per matching color excluding j, restricting every degree
  to 2. At leaf there are 11 edges on 11 vertices, hence all degrees are
  exactly 2. This enumerates every feasible rainbow 2-factor.
* Enumerate the exact covers of K12−j by these factors by branching on a
  yet-uncovered edge. Its unique containing factor in every partition
  appears as one branch. Covers contain exactly five factors. This
  enumerates every unordered feasible local partition, without duplication.
* Translation by 1 or 2 generates all feasible partitions at j=1 or j=2
  individually. This does **not** assume their choices come from one
  partition; all ordered pairs from the different domains are tested.
* The complete pair scan from 0 to 1 tests all pairs. Apply simultaneous
  translation by 1 to get the complete 1-to-2 relation. Every potential
  full quotient induces a two-step path, so test the remaining 0-to-2
  edge on each. No path closes.

| Orbit | Local factors | Local partitions | Compatible 0→1 | Two-step paths | Closed |
|---|---:|---:|---:|---:|---:|
| 0 | 445 | 67 | 0 | 0 | 0 |
| 1 | 487 | 134 | 0 | 0 | 0 |
| 2 | 471 | 157 | 0 | 0 | 0 |
| 3 | 505 | 220 | 0 | 0 | 0 |
| 4, midpoint | 580 | 2734 | 34 | 3 | 0 |

The Python+C++ producer uses dynamic branch ordering; the independent
Python checker directly regenerates every domain 0, 1 and 2, fixes
color order, uses a distinct edge encoding and least-uncovered-edge
branching, and scans pairs in both relations separately. Lean checks
starter covering with no axioms and rejects the displayed first rows
of the three terminal matrices. It does not carry the two larger
searches or the graph reduction, which are covered by the executable
replays and the mathematical argument respectively.

`sh replay.sh` checks hashes and regenerates all logs.
