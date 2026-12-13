# Five-cycle Ramsey upper bound (PR #142)

**[PROVED]** All 14 modules in [`lean/MathProofs/FiveCycleRamsey/`](../MathProofs/FiveCycleRamsey/) are kernel-checked at Lean 4.35.0 + Mathlib `56a005855` with `-DwarningAsError=true`. Their only axioms are `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `native_decide`, and zero `set_option` overrides.

## Headline statements

Every theorem below is proved unconditionally without external assumptions:

| Theorem | Statement |
|---|---|
| `C5Radius.c5free_finite_global` | For every finite `C₅`-free simple graph `G`, `5 * Nat.card G.edgeSet ≤ 27 * G.indepNum ^ 2 + 15 * G.indepNum`. |
| `C5Radius.c5free_finite_sharp_six` | For every finite `C₅`-free simple graph `G`, `Nat.card G.edgeSet ≤ 6 * G.indepNum ^ 2`. |
| `C5Radius.sharp_six_tight_K4` | Sharpness witness: `K₄` on `Fin 4` is `C₅`-free with `indepNum = 1` and `Nat.card edgeSet = 6 = 6 * 1 ^ 2`. |
| `C5Radius.radius2_colorable_four_finite` | Every closed radius-2 ball in a finite `C₅`-free graph is `4`-colorable (and `3`-colorable if `K₄`-free, `2`-colorable if triangle-free). |
| `FiveCycleBound.multicolor_five_cycle_upper` | Every symmetric `(k + 1)`-edge-coloring of a finite complete graph on `V` avoiding monochromatic `5`-cycles satisfies `5 ^ k * (Fintype.card V + 1) ^ 2 ≤ 25 * 54 ^ k * (k + 1).factorial`. |
| `FiveCycleBound.fiveCycleRamseyNum_forces` / `_min` | `fiveCycleRamseyNum k` is the exact multicolor Ramsey number `R_{k+1}(C₅)`: the least order `N` forcing a monochromatic `5`-cycle in every symmetric `(k + 1)`-coloring of `K_N`. |
| `FiveCycleBound.fiveCycleRamseyNum_upper_nat` | `5 ^ k * (fiveCycleRamseyNum k) ^ 2 ≤ 25 * 54 ^ k * (k + 1).factorial`. |
| `FiveCycleBound.fiveCycleRamseyNum_upper_real` | `(fiveCycleRamseyNum k : ℝ) ≤ 5 * Real.sqrt ((54 / 5 : ℝ) ^ k * ((k + 1).factorial : ℝ))`, i.e., `R_K(C₅) ≤ 5 √((54 / 5)^{K - 1} K!)` for `K = k + 1`. |

## Proof map

All modules live under `lean/MathProofs/FiveCycleRamsey/` and are imported by the default target via `lean/Mathproofs.lean`.

| Module | Role |
|---|---|
| `Radius` | `FiveFree`, `NoP4`, `LayerTwo`, `Ball`, `first_noP4`, `second_noP4`, `parent`, `unique_common_parent`, `parents_eq`. |
| `P4` | Structure of `P₄`-free graphs: `Busy`, `Tri`, `colorP4` (proper `3`-coloring, `2`-coloring on triangle-free components). |
| `Glue` | Gluing layer colorings into proper `4`/`3`/`2`-colorings of closed radius-2 balls (`ball_four`, `ball_three`, `ball_two`). |
| `CycleBridge` | `fiveFree_of_no_walk` connecting walk-based `5`-cycle avoidance to `FiveFree`, and Mathlib `Colorable` bridges. |
| `Packing` | Independence packing lemmas `colored_induced_card`, `separated_indep`, `union_indep`, `indep_map`. |
| `LayerPack` | Unique-parent packing `pack_unique_parents` charging first-layer vertices against live second-layer independent sets. |
| `BallLedger` | `ball_charge`: `|B| ≤ 3 α(G)` and `|B| + |A| ≤ 4 α(G)` for every vertex `r`. |
| `Delete` | `split_edge_charge`: deleting `A ∪ B` charges all edges to `G[A]`, `G[R]`, and degrees in `B`. |
| `P4Edge` | `p4_edges_le`: every finite `P₄`-free graph on `n` vertices has at most `n` edges. |
| `BoundArithmetic` | Rational step inequalities `min_layer_charge`, `step_sharp`, `step_asymptotic`. |
| `Global` | Strong induction on `|V|` yielding `c5free_finite_global` and `c5free_finite_sharp_six` (factored to compile cleanly under default heartbeats). |
| `RamseyBridge` | `colorGraph`, `edge_partition`, `indepNum_bound_of_fewer_colors`, `recurrence`, `recurrence_upper`, `recurrence_closed`, `all_colors_closed`. |
| `Final` | `multicolor_five_cycle_upper`. |
| `Main` | `C5Radius.sharp_six_tight_K4`, `FiveCycleBound.ForcesFiveCycle`, `FiveCycleBound.fiveCycleRamseyNum`, `fiveCycleRamseyNum_upper_nat`, `fiveCycleRamseyNum_upper_real`. |

## Scope and preserved dossier

- This family proves an explicit elementary upper bound on `R_K(C₅)` and on `e(G)` vs. `α(G)` for `C₅`-free graphs. It does not claim a lower bound on `R_K(C₅)` or an asymptotic improvement over the known `O(K!^{1/2})` growth order.
- The original Lean 4.27.0 dossier files under `research/verified-combinatorics-frontiers/c5-ramsey/` remain unmodified (all 18 checksums in `SHA256SUMS` intact).
- The accompanying preprint is [`preprints/verified-combinatorics-frontiers/paper.tex`](../../preprints/verified-combinatorics-frontiers/paper.tex); full verification logs are in [`VERIFY-142.md`](../../VERIFY-142.md).
