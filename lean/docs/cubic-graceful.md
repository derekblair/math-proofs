# Graceful labelings of connected cubic graphs through 20 vertices

[Paper](../../preprints/cubic-graceful/paper.pdf) · [TeX](../../preprints/cubic-graceful/paper.tex) · [Census and replay](../../preprints/cubic-graceful/census/) · [Verification](../../VERIFY-172.md) · [Lean umbrella](../MathProofs/CubicGraceful.lean)

```lean
import MathProofs.CubicGraceful

#check CubicGraceful.through12
#print CubicGraceful.Census
#check CubicGraceful.through20_of_censuses
#check CubicGraceful.decode_labeling
#check CubicGraceful.covers_of_mass
```

## The statement boundary

| Scope | Evidence |
| --- | --- |
| **[PROVED]** All connected simple cubic graphs through order 12 | `through12` includes graph generation and evaluation of every surviving table. It works for finite vertex types in any universe. |
| **[PROVED]** Every integer code at every edge count | `decode_labeling` proves the decoded graph has exactly the stated number of edges and that the vertex values give a graceful labeling. |
| **[PROVED]** The coverage test | `covers_of_mass` proves that pairwise nonisomorphic representatives exhaust the labeled class when the sum of their orbit sizes equals the cardinality of that class. |
| **[COMPUTED]** The census through order 20 | The standalone verifier counts 556,471 classes. It checks graph properties, distinctness, automorphism orders and labeled totals independently of the solver. |
| **[CONDITIONAL]** The Lean theorem through order 20 | `through20_of_censuses` still takes one `Census` hypothesis at each of 14, 16, 18 and 20. |

In [Graph](../MathProofs/CubicGraceful/Graph.lean), `Graceful G` means that some vertex function to the natural numbers is injective, takes values at most `Nat.card G.edgeSet`, and realizes every positive difference up to that bound on exactly one unordered edge. `gap` is the absolute difference on `Sym2`. `Cubic G` means every neighbor set has cardinality three. The input is a Mathlib `SimpleGraph`, with a separate `Connected` hypothesis.

## Direct enumeration in Lean

1. [Normalize](../MathProofs/CubicGraceful/Normalize.lean) chooses a lexicographically greatest adjacency matrix. It proves an ordering rule by swapping two columns and the matching rows. A walk across any nontrivial initial cut supplies the connectivity test.
2. [Enumerate](../MathProofs/CubicGraceful/Enumerate.lean) computes the lower half of each row from earlier rows and enumerates the upper entries needed to reach degree three. `enumerate_complete` proves that any ordered target graph occurs. Several orderings of a single graph may occur.
3. [Check](../MathProofs/CubicGraceful/Check.lean) turns the Boolean label test on an actual graph table into `Graceful`. The degree sum fixes the edge count. One witness for each difference accounts for every edge.
4. [Small](../MathProofs/CubicGraceful/Small.lean) checks the 1, 3, 24 and 250 tables at orders 4, 6, 8 and 10. [Partition](../MathProofs/CubicGraceful/Partition.lean) proves that extending concatenated lists preserves the partition. [Twelve](../MathProofs/CubicGraceful/Twelve.lean) checks equality with all 102 five-row prefixes and checks 2,999 completed tables in 27 batches. These evaluations use `decide +kernel`.
5. [Main](../MathProofs/CubicGraceful/Main.lean) excludes smaller and odd orders, transports the result off `Fin n`, and isolates the larger cases.

## The independent computation

[Decode](../MathProofs/CubicGraceful/Decode.lean) reconstructs one edge of each difference from successive digits of a natural number. Its vertex type contains exactly the labels that appear as endpoints. The decoder needs no assumption about the solver. [Mass](../MathProofs/CubicGraceful/Mass.lean) counts relabelings via a bijection between permutations and pairs consisting of a labeled copy and an automorphism. The coverage theorem turns an injective map from the disjoint union of those copy sets into a surjection by counting.

For each remaining order, `Census n r t` asks for `r` pairwise nonisomorphic connected cubic graphs on `Fin n` isomorphic to decoded graphs, an orbit sum of `t`, and a total of `t` connected cubic graphs on this fixed vertex set. The [verifier](../../preprints/cubic-graceful/census/verify.cpp) computes the latter count by a residual-degree recurrence. The formal proof does not evaluate this recurrence or the canonicalization and table checks at those four orders.

The original [order-18](../../research/cubic-graceful-census/order18/README.md) and [order-20](../../research/cubic-graceful-census/order20/ORDER20.md) dossiers describe different catalogues and witness formats. The new census uses the [House of Graphs lists](https://houseofgraphs.org/Cubic) as search inputs. Its compressed output can be verified without downloading those lists.
