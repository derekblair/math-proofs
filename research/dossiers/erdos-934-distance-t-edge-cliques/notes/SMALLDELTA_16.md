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

---
## Addendum (20:50 PT): Δ = 5 is closed at t = 4 (agy R6, independently verified by me)
**Thm R6.1 (PROVED; I re-derived every step).** Let H be a clique in L(G)^t with j = Δ(H), and root it at a vertex v with deg_H(v) = j. Then

  |E(H)| ≤ j + Δ Σ_{r=1}^{t−1} (Δ−1)^r + ½ j (Δ−1)^{t−1}.

**Proof.**
- **Notation.** Use BFS layers N_r from v, rising layers A_r with walk weights w_r, and R_r = N_r∖A_r. F1 holds: no edges from A_r to R_{r+1}.
- **Edges below level t.** Edges with an endpoint at level ≤ t−1 number at most j + ΔΣ_{r=1}^{t−1}(Δ−1)^r − Δ_coll. Here Δ_coll = (Δ−1)C_{t−1} + #(non-H edges A_{t−1}A_t), and C_{t−1} = Σ_{A_{t−1}}(w−1).
- **Edges at level ≥ t.**
  - F2 gives w̃(x) + w̃(y) ≥ j on these edges, with w̃ = min(j, w_t).
  - Take weights y_k = k/(2(j−k)) for k ≤ j/2, and y_k = 1 − (j−k)/(2k) otherwise. They satisfy y_k + y_{j−k} = 1 and y_k(j−m) ≤ k/2 + max(0, k−m).
  - These weights give |E_{t,t}| ≤ ½Σw̃ + Δ_coll ≤ ½j(Δ−1)^{t−1} + Δ_coll.
- **Total.** Adding the two bounds, Δ_coll cancels exactly. ∎

**Thm R6.2 (PROVED; I checked the certificates in exact Fraction arithmetic).** At t = 4 and Δ = 5, LP certificates (y, α, γ ≤ 1) for each j = Δ(H) ∈ {1, …, 5} give |E| ≤ 421, 486, 499, 552 and **572** respectively.

**Consequences.**

| t = 4 | R6.1 cap | ratio | with R6.2 |
|---|---|---|---|
| Δ = 3 | 57 | 0.704 | |
| Δ = 4 | 214 | 0.836 | |
| Δ = 5 | 585 | 0.936 | **572, ratio 0.9152 < 1** |
| Δ = 6 | 1311 | 1.0116 | open |

**So ratio > 1 is impossible at t = 4 for every Δ ≤ 5.** Δ = 6 is the first open case.

**Exact checks** (scripts/lat2t/r16/check_r6.py), all with 0 failures:
- the certificate inequalities and the weight properties for j ≤ 40;
- brute force over all maximal cliques of L(G)^t on 600 random graphs with Δ ≤ 4 and t ∈ {2, 3, 4}, plus C5, C7, C9, Petersen and Heawood: 5,099 cliques. 28 cases are tight, e.g. C5 at t = 2 and C9 at t = 4.

**Literature.**
- R6.1 is the sharp single-root form of Cambie–Cames van Batenburg–de Joannis de Verclos–Kang, Prop. 13 (SIAM J. Discrete Math. 2022). Their remark after Prop. 13 says the exact maximum under Prop. 13's conditions is Σ_{m=1}^{t−1}Δ(Δ−1)^{m−1} + (3/2)Δ(Δ−1)^{t−1}, which is 585 at (t, Δ) = (4, 5), and that it is attained for even Δ. The bound they actually prove is (3/2)|E(T_{t,Δ})|, which is 637.5 > 625 there.
- So the 585 cap is essentially in the literature, as a stated remark. R6.1 gives a complete proof. The odd-j LP refinement (572) and the explicit "Δ ≤ 5 closed at t = 4" consequence are, as far as I know, not stated in that paper. I have not done a full literature search.
- By their remark, single-root counting cannot close Δ = 6, since its exact maximum is attained for even Δ. Δ = 6 needs a multi-root argument.
- The Lean file (Δ ≤ 4, cap 681) is superseded mathematically. R6.1 is formalizable (finite BFS plus rational weights) but is NOT yet formalized.

## Round 17: Lean
Theorems R6.1 (|E| ≤ 585) and R6.2 (|E| ≤ 572) at t = 4, Δ ≤ 5 are now formalized in Lean: `e934_t4_le_585` and `e934_t4_le_572`, from the general `e934_root_bound`, in lean/Mathproofs/Combinatorics/Erdos934SmallDelta.lean. The only axioms used are propext, Classical.choice and Quot.sound. So ratio > 1 at t = 4 is ruled out for every Δ ≤ 5, and this is machine-checked.
