# Three disjoint marks: exhaustive verification through order 13

If a simple graph is an edge-disjoint union of two Hamilton cycles, call one red. At every order at most 13, every matching of three edges of the red cycle is contained in a second Hamilton cycle. This is a finite computational result for the **Hamilton-decomposable** model, not a theorem for larger graphs or a solution of Sheehan's conjecture.

There is no matching of three edges below order six. For the other orders, relabel the red cycle as the numerical cycle. A dihedral relabeling maps any triple of marks to one whose three cyclic gaps, measured between their start indices, occur in sorted order. Rotation permutes the gaps cyclically; reflection reverses their order, and together these realize all six permutations. Disjointness is equivalent to all gaps being at least two. Because every labeled blue cycle disjoint from the numerical red cycle is tested, restricting the marks to orbit representatives loses no instances. The second checker instead enumerates all actual mark masks and computes their dihedral orbits directly.

| Order | Undirected blue cycles with fixed red | Red mark orbits | Tests per checker |
|---|---:|---:|---:|
| 6 | 3 | 1 | 3 |
| 7 | 23 | 1 | 23 |
| 8 | 177 | 2 | 354 |
| 9 | 1,553 | 3 | 4,659 |
| 10 | 14,963 | 4 | 59,852 |
| 11 | 157,931 | 5 | 789,655 |
| 12 | 1,814,453 | 7 | 12,701,171 |
| 13 | 22,566,237 | 8 | 180,529,896 |

Two exact checkers agree on **194,085,613 normalized tests** with no singleton. The first contracts every marked edge as an oriented two-vertex block and searches block paths from a fixed oriented marked edge, stopping after finding two completions. Every marked-cycle listing has one orientation and starting block in this convention. The second never contracts edges. It traverses ordinary vertex paths from vertex zero, takes one orientation per undirected cycle, and updates a bit set indicating which mark orbits have been seen in at least two distinct cycles. Every case is accepted only after a second cycle is found. At order 13 the second traversal visited 3,710,791,403 partial path states.

The [four-mark counterexample](FOUR-MARKS.md) at order 11 demonstrates that analogous verification for four marks fails. These finite three-mark replays complement, but do not certify beyond the scope of, the theorem for [marked four-edge cuts](../sheehan-marked-four-cut/CUT-MARK-PARITY.md). No novelty priority or full Lean verification of the census is claimed.
