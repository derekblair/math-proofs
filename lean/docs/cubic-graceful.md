# Graceful labelings of connected cubic graphs through 20 vertices

[Paper](../../preprints/cubic-graceful/paper.pdf) · [TeX](../../preprints/cubic-graceful/paper.tex) · [Census and replay](../../preprints/cubic-graceful/census/) · [Verification](../../VERIFY-172.md) · [Lean umbrella](../MathProofs/CubicGraceful.lean)

```lean
import MathProofs.CubicGraceful

#check CubicGraceful.through20
#print axioms CubicGraceful.through20
#print axioms CubicGraceful.census14
#print axioms CubicGraceful.census16
#print axioms CubicGraceful.census18
#print axioms CubicGraceful.census20
#print CubicGraceful.Census
#check CubicGraceful.through20_of_censuses
#check CubicGraceful.decode_labeling
#check CubicGraceful.covers_of_mass
```

## The statement boundary

| Scope | Evidence |
| --- | --- |
| **[PROVED]** All connected simple cubic graphs through order 12 | `through12` includes graph generation and evaluation of every surviving table. It works for finite vertex types in any universe. |
| **[PROVED]** All connected simple cubic graphs through order 20 | `through20` uses the kernel-checked `census14`, `census16`, `census18` and `census20`. It requires only a finite vertex type, connectivity, cubicity and the order bound. |
| **[PROVED]** Every integer code at every edge count | `decode_labeling` proves the decoded graph has exactly the stated number of edges and that the vertex values give a graceful labeling. |
| **[PROVED]** The coverage test | `covers_of_mass` proves that pairwise nonisomorphic representatives exhaust the labeled class when the sum of their orbit sizes equals the cardinality of that class. |
| **[COMPUTED]** The census through order 20 | The standalone verifier counts 556,471 classes. It checks graph properties, distinctness, automorphism orders and labeled totals independently of the solver. |
| **[PROVED]** The general reduction | `through20_of_censuses` separates the general argument from the four finite cases. `through20` discharges all four hypotheses. |

In [Graph](../MathProofs/CubicGraceful/Graph.lean), `Graceful G` means that some vertex function to the natural numbers is injective, takes values at most `Nat.card G.edgeSet`, and realizes every positive difference up to that bound on exactly one unordered edge. `gap` is the absolute difference on `Sym2`. `Cubic G` means every neighbor set has cardinality three. The input is a Mathlib `SimpleGraph`, with a separate `Connected` hypothesis.

## Direct enumeration in Lean

1. [Normalize](../MathProofs/CubicGraceful/Normalize.lean) chooses a lexicographically greatest adjacency matrix. It proves an ordering rule by swapping two columns and the matching rows. A walk across any nontrivial initial cut supplies the connectivity test.
2. [Enumerate](../MathProofs/CubicGraceful/Enumerate.lean) computes the lower half of each row from earlier rows and enumerates the upper entries needed to reach degree three. `enumerate_complete` proves that any ordered target graph occurs. Several orderings of a single graph may occur.
3. [Check](../MathProofs/CubicGraceful/Check.lean) turns the Boolean label test on an actual graph table into `Graceful`. The degree sum fixes the edge count. One witness for each difference accounts for every edge.
4. [Small](../MathProofs/CubicGraceful/Small.lean) checks the 1, 3, 24 and 250 tables at orders 4, 6, 8 and 10. [Partition](../MathProofs/CubicGraceful/Partition.lean) proves that extending concatenated lists preserves the partition. [Twelve](../MathProofs/CubicGraceful/Twelve.lean) checks equality with all 102 five-row prefixes and checks 2,999 completed tables in 27 batches. These evaluations use `decide +kernel`.
5. [Main](../MathProofs/CubicGraceful/Main.lean) excludes smaller and odd orders and transports the result off `Fin n`. The degree sum lets `through_next` extend an even bound by two using the result at the next even order.

## Counting labeled copies in Lean

[Decode](../MathProofs/CubicGraceful/Decode.lean) reconstructs one edge of each difference from successive digits of a natural number. Its vertex type contains exactly the labels that appear as endpoints. The decoder needs no assumption about the solver. [Mass](../MathProofs/CubicGraceful/Mass.lean) counts relabelings via a bijection between permutations and pairs consisting of a labeled copy and an automorphism. The coverage theorem turns an injective map from the disjoint union of those copy sets into a surjection by counting.

For each order, [`Census n r t`](../MathProofs/CubicGraceful/Census.lean) asks for `r` pairwise nonisomorphic connected cubic graphs on `Fin n` isomorphic to decoded graphs, an orbit sum of `t`, and a total of `t` connected cubic graphs on this fixed vertex set. The [verifier](../../preprints/cubic-graceful/census/verify.cpp) computes the latter count by a residual-degree recurrence. At orders 14, 16, 18 and 20 Lean gets the exact connected count by bounding the total and accounting for both connected and disconnected graphs.

1. [DegreeBound](../MathProofs/CubicGraceful/DegreeBound.lean) fixes the three sets of vertices of positive degree. It isolates a vertex of minimum positive degree and records its neighborhood. The record and the residual graph recover the original graph. Counting the possible records gives an upper bound for all labeled cubic graphs.
2. [Refine](../MathProofs/CubicGraceful/Refine.lean) checks the three neighbors per vertex. It computes the diagonal of a power of `2I + A`, where `A` is the adjacency matrix, with a radix large enough to prevent carries. The resulting colors and a symmetric function of neighboring colors give an isomorphism invariant. When all diagonal entries agree at order 20, we mark each vertex in turn and use its color after ten rounds of refinement. Refinement and fixing individual vertices in turn give an upper bound on the automorphism order. A collision can prevent a certificate from passing. It cannot certify a false distinction.
3. [Readback](../MathProofs/CubicGraceful/Readback.lean) checks an earlier neighbor at every noninitial vertex and proves the isomorphism to the decoded graph for each connected row. A disconnected row specifies a nonempty proper prefix with no edge leaving it.
4. [Certificate](../MathProofs/CubicGraceful/Certificate.lean) checks the strict order of fingerprints, including the boundaries between batches. A weight times the automorphism upper bound must be at most the factorial of the order. Hence the sum of weights bounds the population from below. `Refine.close` proves that both populations and the connected orbit sum must be exact when the weights reach the common upper bound.

| Kernel certificates | Connected classes | Disconnected classes | Connected weight | Disconnected weight | Upper bound on all graphs |
| --- | ---: | ---: | ---: | ---: | ---: |
| [14 vertices](../MathProofs/CubicGraceful/Fourteen.lean) | 509 | 31 | 19,491,385,914,000 | 15,245,900,670 | 19,506,631,814,670 |
| [16 vertices](../MathProofs/CubicGraceful/Sixteen.lean) | 4,060 | 147 | 50,233,275,604,512,000 | 29,683,109,280,825 | 50,262,958,713,792,825 |
| [18 vertices](../MathProofs/CubicGraceful/Eighteen.lean) | 41,301 | 809 | 187,663,723,374,359,232,000 | 84,114,515,340,655,800 | 187,747,837,889,699,887,800 |
| [20 vertices](../MathProofs/CubicGraceful/Twenty.lean) | 510,489 | 5,855 | 975,937,986,889,287,117,696,000 | 335,974,271,076,054,435,825 | 976,273,961,160,363,172,131,825 |

The [certificate generator](../../preprints/cubic-graceful/census/certificates.py) prepares candidate rows. All data for these orders appear directly in the Lean modules. [Input](../MathProofs/CubicGraceful/Input.lean) expands the order-20 connected entries from compact integers. The elaborator supplies terms to the same `block` theorem used for the other orders. Its output still has to pass each check. The kernel needs no external files or programs to check a batch.

## External computation

The original [order-18](../../research/cubic-graceful-census/order18/README.md) and [order-20](../../research/cubic-graceful-census/order20/ORDER20.md) dossiers describe different catalogues and witness formats. The new census uses the [House of Graphs lists](https://houseofgraphs.org/Cubic) as search inputs. Its compressed output can be verified without downloading those lists.
