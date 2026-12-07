# The elementary small-Δ bound: at t = 4, ratio > 1 is impossible for Δ ≤ 4 (round 16)

**Status: PROVED, and formalized in Lean 4 + Mathlib.** The Lean file is `lean/Mathproofs/Combinatorics/Erdos934SmallDelta.lean`. It contains no `sorry` and no `native_decide`, and it depends only on the axioms propext, Classical.choice and Quot.sound.

## Statement
Let G be a finite simple graph with maximum degree ≤ Δ, and let t ≥ 1. Let E be a set of edges that is a clique in L(G)^t. It is enough to require this relative to one edge e = ab ∈ E. For f ≠ e, the line-graph distance is d_L(e, f) = 1 + min_{x∈e, y∈f} d_G(x, y). So every f ∈ E∖{e} has an endpoint joined to a or b by a walk of length ≤ t − 1. Then

  |E| ≤ 1 + 2 Σ_{k=1}^{t} (Δ−1)^k.

At t = 4 this gives:

| Δ | bound | Δ⁴ | ratio cap |
|---|---|---|---|
| 1 | 1 | 1 | 1 |
| 2 | 9 | 16 | 0.5625 |
| 3 | 61 | 81 | 0.753 |
| 4 | 241 | 256 | 0.941 |
| 5 | 681 | 625 | 1.0896 |

So |E| ≤ Δ⁴ for every Δ ≤ 4, with strict inequality for 2 ≤ Δ ≤ 4. Hence ratio |E|/Δ⁴ > 1 is impossible at t = 4 for Δ ≤ 4, and Δ = 5 is the first open case, with cap 1.0896. Up to the +1, the bound is the number of non-backtracking walks of length 1..t that leave e, so it is sharp for Moore-type local trees. It is far from (3/2)Δ^t only because the 2(Δ−1)^t term is ≈ 2Δ^t for large Δ. For small Δ the (1 − 1/Δ)^t loss dominates.

## Proof
Let B_k be the set of vertices at distance ≤ k from {a, b}, and let L_k := B_k ∖ B_{k−1} with L_0 = {a, b}.
1. **|L_k| ≤ 2(Δ−1)^k.** Every v ∈ L_k has a neighbour in B_{k−1}: its BFS parent for k ≥ 1, or its partner in {a, b} for k = 0. So v has ≤ Δ − 1 neighbours outside B_{k−1}. Every vertex of L_{k+1} is such a neighbour of some v ∈ L_k.
2. **Covering the edges of E.** Take f = yw ∈ E∖{e}. Let k ≤ t − 1 be minimal with y ∈ B_k or w ∈ B_k, and let v be that endpoint. Then v ∈ L_k, and the other endpoint u satisfies u ∉ B_{k−1}. For k = 0 we need u ∉ {a, b}, which holds since f ≠ ab. So f ∈ Out_k := {vu : v ∈ L_k, u ∈ N(v) ∖ B_{k−1}}, and |Out_k| ≤ (Δ−1)|L_k| ≤ 2(Δ−1)^{k+1}.
3. **Summing:** |E| ≤ 1 + Σ_{k<t} 2(Δ−1)^{k+1}. ∎

## Lean
- `SimpleGraph.e934_card_le_of_near` is the general bound, for every t.
- `SimpleGraph.e934_t4_small_delta` is the t = 4, Δ ≤ 4 corollary: |E| ≤ Δ⁴, and |E| < Δ⁴ when 2 ≤ Δ.
- Both are checked with `lake env lean` against Mathlib 56a0058 (Lean v4.35.0), under ulimit -v 24 GB (virtual; needed for the olean mmap), with one job. The compile takes about 6 s.
- The file is not yet added to the `Mathproofs.Combinatorics` aggregate import. It is standalone, to avoid triggering a full library rebuild.
