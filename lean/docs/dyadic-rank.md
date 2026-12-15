# Dyadic cut rank and parallel paths

[Paper](../../preprints/dyadic-rank/paper.pdf) · [Lean entry point](../MathProofs/DyadicRank.lean) · [Audit](../DyadicRankAudit.lean) · [Verification and open claims](../../VERIFY-182.md)

**Partial verification of PR #182.** The proofs below concern finite sums, rational matrices, dimensions and an explicit arithmetic charge. The research packets propose faster algorithms on raw adjacency lists. The formalization has no time bound for reading the input, choosing a basis or multiplying matrices.

## Reading the statements

Import `MathProofs.DyadicRank`. All results except the four-cycle block lemmas are in namespace `DyadicRank`. A vertex type has `Fintype` and decidable equality. An `Order` is a duplicate-free list covering this type. Its order determines every bisection. An adjacency function returns a finite set of neighbors at each vertex. A simple undirected host has no self-memberships and has symmetric membership.

| File | Checked result | Interpretation |
|---|---|---|
| [TaggedBlock](../MathProofs/DyadicRank/TaggedBlock.lean) | `DyadicCycleCount.occupiedMixedTrace` | The two original semiring lemmas now apply to the entries of XB and BY with both tag sets computed by image. The given cut entries must have the form β(aᵢ,bⱼ). |
| [Fourth](../MathProofs/DyadicRank/Fourth.lean) | `DyadicCycleCount.fourth_trace` | The full fourth-trace split for symmetric diagonal blocks over the rationals. Grouping then applies directly to its mixed product. |
| [Cuts](../MathProofs/DyadicRank/Cuts.lean) | rank_cut, outgoing_child, outgoing_product, outgoing_path | Masking outside a rectangle preserves its rectangular rank. Outgoing rank adds across products. Multiplication by a diagonal cannot increase it. |
| [Contraction](../MathProofs/DyadicRank/Contraction.lean) | factor_exists, coord_bound, balanced_eq | A basis gives exactly rank-many columns. If each rank is at most R, a group of s paths has at most Rˢ coordinates. Pairing weighted moments gives the full directed cross sum. Zero ranks and empty groups are included. |
| [Layout](../MathProofs/DyadicRank/Layout.lean) | path_width, dyadic_eq | A path of ℓ edges has directed sibling ranks at most ℓHr if all original sibling ranks are at most r. H is the ceiling base-two logarithm of the order length. Both orientations are evaluated and the Boolean flag controls equal endpoints. |
| [Paths](../MathProofs/DyadicRank/Paths.lean) | parallel_literal | For each labeled path with ℓ−1 internal weights, an assignment is a function on Fin (ℓ−1). The sum includes all collisions. Three paths give a theta pattern when at most one is a single edge. |
| [Bicliques](../MathProofs/DyadicRank/Bicliques.lean) | inj_step, biclique_literal | For length-two paths on a loopless host, remove equal endpoints. Inserting a new middle role either leaves it free or subtracts a coincidence with one injectively placed tail role. This computes signed labeled injections without needing a partition library. |
| [Copies](../MathProofs/DyadicRank/Copies.lean) | biclique_copies | In a linearly ordered symmetric loopless host, unit weights give 2·p! times the number of choices of x < y and a p-subset of common neighbors. The two-vertex shore is distinguished. For p ≥ 3 it is identifiable by the degrees in the selected edge set. |
| [Cycles](../MathProofs/DyadicRank/Cycles.lean) | fullSupport_eq, cycles_literal | A closed path with k−1 internal weights tests the support of all k departures. Alternating deletion within k-subsets keeps precisely the injective tuples. This is a reference formula with binomial(n,k)·2ᵏ terms. |
| [Schedule](../MathProofs/DyadicRank/Schedule.lean) | charge_le, theta_exponent, treeCharge_le | For p ≥ 2, w ≥ 2 and R ≥ 1, the three proposed local charge expressions sum to at most HnRᵉ. Here e = p − ⌊p/2⌋(3−w). This theorem concerns those expressions alone. |

The audit instantiates the three-path and unweighted labeled biclique statements on neighbor sets. It also traverses every declaration in each family module and rejects any axiom outside the three standard dependencies. The public paper records which steps use rational basis choice and which cost assertions would require additional algorithms.
