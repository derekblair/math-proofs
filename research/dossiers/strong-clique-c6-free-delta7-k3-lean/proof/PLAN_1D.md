# Lean 4 Formalization Plan: Target Theorem 1D (`LD7`: $k = 3$, $\Delta \ge 7$, $\omega'_2(G) \le 5(\Delta - 2)$)

- **Date:** 2026-11-29 (PST)
- **Target Paper Proof:** [PROOF_1D_D7.md](file:///workspace/research/STRC6/ld7/PROOF_1D_D7.md) (`Status: READY`, pure analytical Route (a) of [d67/ROUTES.md](file:///workspace/research/STRC6/d67/ROUTES.md), zero SAT, zero `cake_lpr`).
- **Package Name & Root:** New downstream Lean 4 package `LD7` at `/workspace/research/STRC6/ld7/src/LD7/*.lean` (compiled `.olean` artifacts strictly in `/tmp/ld7/LD7`, zero `.olean` files inside `/workspace`).
- **Read-Only Verified Upstream Dependencies (Zero Edits Permitted):**
  - `CCKP43` (`STRC6/cckp43/src/CCKP43`, PR #188, `8/8 OK`);
  - `LD3` (`STRC6/ld3/src/LD3`, PR #204, `10/10 OK`);
  - `LD10` (`STRC6/ld10/src/LD10`, PR #208, `VERIFY_1B.md`: `PASS`);
  - `LD8` (`STRC6/ld8/src/LD8`, PR #210, `VERIFY_1C.md`: `PASS`, `20/20` modules, `≤ 421` LOC, peak `~242 MB`).
- **Toolchain & Resource Envelope:** Lean `v4.33.1` (`/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`), pinned Mathlib `0df444a3` (`/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib`), sequential runner `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` (`-j1 -M 3000 -s 65536`), `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/cckp43:/tmp/ld3:/tmp/ld10:/tmp/ld8:/tmp/ld7"`.
- **Hard Engineering Discipline:**
  - Every module strictly **`≤ ~420` LOC** (planned `100–370` LOC) and **`≤ ~250 MB`** peak RSS (planned `165–235 MB`);
  - **Zero** `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `@[extern`, `ofReduceBool`, `trustCompiler`, `set_option`, `local instance`, `attribute [instance]`, `import Mathlib` (whole-library), `import Mathlib.Tactic.*`, `#eval`, `#reduce`, or `interval_cases` on big ranges (in fact zero `interval_cases` anywhere, matching `LD8/VERIFY_1C.md:84`!);
  - **Zero** `decide` over large finite types (`decide` restricted strictly to tiny ground arithmetic `Nat.choose k 2` for `k ≤ 5`, `7 ≤ 7`, `h7` table entries, and `Fin 0` / `Fin 7` sanity checks);
  - **Zero** `DecidableRel` / `DecidableEq` instance diamonds (`LD10/CRITIQUE_1B.md` `MAJOR-1`);
  - **Every** Mathlib and `LD*` declaration cited below has been `rg`-confirmed with exact `file:line` against pinned Mathlib and verified upstream sources (never citing non-existent lemmas such as `Finset.card_eq_five`).

---

## 1. Exact Lean 4 Statements of Headline Theorems (`LD7/Main.lean`) and Sharpness / Non-Vacuity (`LD7/Sanity.lean`)

### 1.1 Pure-Mathlib Headline Theorems (`STRC6/ld7/src/LD7/Main.lean`)

Matching verified `LD8/Main.lean:15–96` verbatim in style, purity, and `DecidableRel` handling:
- All public headline theorems live **outside** `open scoped Classical`, use **100% pure Lean/Mathlib head symbols** (`SimpleGraph`, `Fintype`, `DecidableRel`, `SimpleGraph.maxDegree`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.edgeSet`, `SimpleGraph.lineGraph`, `SimpleGraph.edist`, `Finset`, `Sym2`), accept the caller's `[DecidableRel G.Adj]`, and state `7 ≤ Δ` and `C.card ≤ 5 * Δ - 10` (names suffixed `_d7`).
- The classical proof sits inside `section ClassicalBridge; open scoped Classical`, and `c6free_strongClique_le_d7` bridges the caller's `[DecidableRel G.Adj]` to the classical `Fintype ↑(G.neighborSet v)` degree instance via `convert (G.degree_le_maxDegree v).trans hmax; rfl` (identical to verified `LD8/Main.lean:59–62`), completely preventing the `DecidableRel` instance diamond (`LD10/CRITIQUE_1B.md` `MAJOR-1`).

```lean
import LD7.CaseU01_D7
import LD7.CaseU2_D7
import LD7.CaseU3_D7
import LD7.CaseU4_D7
import LD7.CaseU5_D7
import LD3.TutteBerge

namespace LD7

open SimpleGraph CCKP43 LD3

section ClassicalBridge

open scoped Classical

private lemma c6free_strongClique_le_d7_cl {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 7 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hC6 : IsC6Free G)
    (C : Finset (Sym2 V))
    (hS : IsStrongCliqueSet G C) :
    C.card ≤ 5 * Δ - 10 := by
  let H := edgeInducedGraph G C hS.1
  have hmatch : matchingNumber H ≤ 5 := matchingNumber_le_five G hC6 C hS
  obtain ⟨U, hU_TB, _⟩ := tutte_berge_exists H
  have hTB : U.card + compHalfSum H U ≤ 5 := by omega
  by_cases hle1 : U.card ≤ 1
  · exact case_U_le_1_d7 hΔ hdeg hC6 hS hle1 hTB
  · by_cases h2 : U.card = 2
    · exact case_U_eq_2_d7 G hΔ hdeg hC6 hS h2 (by omega)
    · by_cases h3 : U.card = 3
      · exact case_U_eq_3_d7 G hΔ hdeg hC6 hS h3 (by omega)
      · by_cases h4 : U.card = 4
        · exact case_U_eq_4_d7 G hΔ hdeg hC6 hS h4 (by omega)
        · have h5 : U.card = 5 := by omega
          exact case_U_eq_5_d7 G hΔ hdeg hC6 hS h5 (by omega)

end ClassicalBridge

/-- **Theorem 1D (`k = 3`, `7 ≤ Δ`)**: In any finite `C₆`-free simple graph `G` with
    `7 ≤ Δ` and `G.maxDegree ≤ Δ`, every strong clique `C` of `E(G)` satisfies
    `C.card ≤ 5 * Δ - 10`. -/
theorem c6free_strongClique_le_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 7 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC6_raw : ¬∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 := by
  have hC6 : IsC6Free G := hC6_raw
  have hS : IsStrongCliqueSet G C :=
    ⟨hC_sub, fun e₁ he₁ e₂ he₂ =>
      (strongAdj_iff_lineGraph_edist_le_two G ⟨e₁, hC_sub e₁ he₁⟩ ⟨e₂, hC_sub e₂ he₂⟩).mpr
        (hC_dist e₁ he₁ e₂ he₂ (hC_sub e₁ he₁) (hC_sub e₂ he₂))⟩
  have hdeg_cl : ∀ (v : V) (inst : Fintype ↑(G.neighborSet v)),
      @SimpleGraph.degree V G v inst ≤ Δ := fun v inst => by
    convert (G.degree_le_maxDegree v).trans hmax; rfl
  exact c6free_strongClique_le_d7_cl G hΔ (fun v => hdeg_cl v _) hC6 C hS

/-- **Corollary (`Δ = G.maxDegree`, `7 ≤ G.maxDegree`)**: Every strong clique `C` in a `C₆`-free
    graph `G` with `7 ≤ G.maxDegree` has `C.card ≤ 5 * G.maxDegree - 10`. -/
theorem c6free_strongClique_le_maxDegree_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hΔ : 7 ≤ G.maxDegree)
    (hC6 : ¬∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * G.maxDegree - 10 :=
  c6free_strongClique_le_d7 G hΔ le_rfl hC6 C hC_sub hC_dist

/-- Specialization of Theorem 1D (`k = 3`, `7 ≤ Δ`) to `Fin N`. -/
theorem c6free_strongClique_le_fin_d7 {N Δ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj]
    (hΔ : 7 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC6 : ¬∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 :=
  c6free_strongClique_le_d7 G hΔ hmax hC6 C hC_sub hC_dist

end LD7

#print axioms LD7.c6free_strongClique_le_d7
#print axioms LD7.c6free_strongClique_le_maxDegree_d7
#print axioms LD7.c6free_strongClique_le_fin_d7
```

### 1.2 Sharpness & Non-Vacuity Statements (`STRC6/ld7/src/LD7/Sanity.lean`)

Following verified `LD8/Sanity.lean` AND strictly avoiding `LD10/CRITIQUE_1B.md` `MAJOR-1` (`DecidableRel` / `DecidableEq` instance diamonds) and `LD8/CRITIQUE_1C.md` `MAJOR-3`:
- Define `hairyK5Delta_d7 (Δ : ℕ) : SimpleGraph (Fin (5 * (Δ - 3)))` and `hairyK5DeltaEdges_d7 (Δ : ℕ)` with a computable `DecidableRel (hairyK5Delta_d7 Δ).Adj` (because `hairyK5Delta_sharp_d7` invokes pure-Mathlib `c6free_strongClique_le_fin_d7`, which takes `[DecidableRel G.Adj]`), reusing the verified `5 ≤ Δ` proof structure from `LD8/Sanity.lean:14–219` (without importing `LD8.Sanity`).
- Provide **five** concrete sharpness & non-vacuity theorems:
  1. **S1 (`hairyK5Delta_sharp_d7`):** Universal sharpness for ALL `7 ≤ Δ`, proving `maxDegree = Δ`, `C₆`-free, strong clique of size `5 * Δ - 10`, and instantiating `c6free_strongClique_le_fin_d7` directly.
  2. **S2 (`hairyK5Delta7_concrete`):** Boundary sharpness at **`Δ = 7`** on `Fin 20` (`maxDegree = 7`, `|C| = 25 = 5 * 7 - 10`).
  3. **S3 (`hairyK5Delta8_concrete`):** Boundary sharpness at **`Δ = 8`** on `Fin 25` (`maxDegree = 8`, `|C| = 30 = 5 * 8 - 10`).
  4. **S4 (`empty_graph_nonvacuity_d7`):** Empty-type `Fin 0` non-vacuity at `Δ = 7` (`(⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 7 ∧ (∅ : Finset (Sym2 (Fin 0))).card ≤ 5 * 7 - 10`).
  5. **S5 (`k4dotK4_nonvacuity_d7`):** Classical-section non-vacuity witness on `k4dotK4Witness7 : SimpleGraph (Fin 7)` (two $K_4$'s glued at vertex `0`: `T₁ = {1, 2, 3}`, `T₂ = {4, 5, 6}`, `12` edges, `deg(0) = 6`), **with ZERO `DecidableRel` instance declared on `k4dotK4Witness7`** (strict `LD10/CRITIQUE_1B.md MAJOR-1` discipline!), proving inside `section ClassicalSanity; open scoped Classical`:
     - `IsC6Free k4dotK4Witness7`,
     - `IsExtR3Free k4dotK4Witness7`,
     - `k4dotK4Witness7.edgeFinset.card = 12`,
     - `IsK4DotK4 k4dotK4Witness7` (instantiating Lemma D10 `LD7.c6free_extR3_le7_ge12_is_K4dotK4` directly!),
     - and `∀ v : Fin 7, k4dotK4Witness7.degree v ≤ 7` in one line via `Nat.le_of_lt (k4dotK4Witness7.degree_lt_card_verts v)` (matching `Classical` instance definitionally, zero diamond!).

```lean
theorem hairyK5Delta_sharp_d7 (Δ : ℕ) (hΔ : 7 ≤ Δ) :
    (hairyK5Delta_d7 Δ).maxDegree = Δ ∧
      (¬∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta_d7 Δ).Walk u u), p.IsCycle ∧ p.length = 6) ∧
      (∀ e ∈ hairyK5DeltaEdges_d7 Δ, e ∈ (hairyK5Delta_d7 Δ).edgeSet) ∧
      (∀ e₁ ∈ hairyK5DeltaEdges_d7 Δ, ∀ e₂ ∈ hairyK5DeltaEdges_d7 Δ,
        ∀ (he₁ : e₁ ∈ (hairyK5Delta_d7 Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta_d7 Δ).edgeSet),
        (hairyK5Delta_d7 Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
      (hairyK5DeltaEdges_d7 Δ).card = 5 * Δ - 10 ∧
      (hairyK5DeltaEdges_d7 Δ).card ≤ 5 * (hairyK5Delta_d7 Δ).maxDegree - 10

theorem hairyK5Delta7_concrete :
    (hairyK5Delta_d7 7).maxDegree = 7 ∧
      (hairyK5DeltaEdges_d7 7).card = 25 ∧
      (hairyK5DeltaEdges_d7 7).card ≤ 5 * (hairyK5Delta_d7 7).maxDegree - 10

theorem hairyK5Delta8_concrete :
    (hairyK5Delta_d7 8).maxDegree = 8 ∧
      (hairyK5DeltaEdges_d7 8).card = 30 ∧
      (hairyK5DeltaEdges_d7 8).card ≤ 5 * (hairyK5Delta_d7 8).maxDegree - 10

theorem empty_graph_nonvacuity_d7 :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 7 ∧ (∅ : Finset (Sym2 (Fin 0))).card ≤ 5 * 7 - 10

-- Inside `section ClassicalSanity; open scoped Classical` (ZERO DecidableRel instance on k4dotK4Witness7!):
theorem k4dotK4_nonvacuity_d7 :
    IsC6Free k4dotK4Witness7 ∧ IsExtR3Free k4dotK4Witness7 ∧
      k4dotK4Witness7.edgeFinset.card = 12 ∧ IsK4DotK4 k4dotK4Witness7 ∧
      (∀ v : Fin 7, k4dotK4Witness7.degree v ≤ 7)
```

*(Sections 2–5 follow incrementally below.)*

---

## 2. Package Architecture, Upstream Reuse vs. Minimal Forks, Module DAG, and Memory Budget

### 2.1 Unchanged Verified Upstream Modules Reused Directly by Import (Zero Edits)

Every verified declaration from `CCKP43`, `LD3`, `LD10`, and `LD8` that already holds at $\Delta \ge 7$ (or is $\Delta$-independent) is imported directly without copying or modification:

- **From `CCKP43` (read-only):** `CCKP43.IsStrongCliqueSet`, `CCKP43.strongAdj_iff_lineGraph_edist_le_two`, `CCKP43.isCycle_exists_two_adj`.
- **From `LD3` (read-only):**
  - `LD3.Defs`: `IsC6Free`, `isC6Free_of_le`, `isC6Free_of_embedding`, `edgeInducedGraph`, `edgeInducedGraph_le`, `edgeInducedGraph_edgeFinset`, `edgeInducedGraph_degree_le`, `matchingNumber_le_five`.
  - `LD3.TutteBerge` & `LD3.TutteBergeEasy`: `tutte_berge_exists`, `delGraph_card_verts`, `card_edgeFinset_delGraph_eq_sum_components`, `delGraph_edges_zero_of_compHalfSum_zero`.
  - `LD3.CommonC6`: `K33_contains_C6`, `P3_weak_C6`, `step5_bipartite_C6_common_nbrs`, `card_inter_tri_bound`, `card_edgeFinset_add_induce_eq`, `card_edgeFinset_le_sum_deg_add_del`.
  - `LD3.CaseU4`: `k3_u4_accounting`, `u4_triple_inter_bound`.
  - `LD3.CaseU5_Accounting`: `step4_u5_accounting`, `case_U5_compl_maxdeg_le_one` (`6 ≤ Δ` verbatim!), `u5_p3weak_trigger` (`7 ≤ Δ` verbatim!).
- **From `LD10` (read-only):**
  - `LD10.CaseU5_SumBound`: `exists_two_min_image`, `nonEdgeCount_comm`, `nonEdgeCount_union_left`, `nonEdgeCount_union_right`, `nonEdgeCount_self_le`.
  - `LD10.CaseU4_K3` *(strictly isolated to lightweight callers!)*: `exists_unique_comp_k3_or_le_two`, **`u4_k3_claimA_nonempty_C0_nbr`** (reused verbatim in `CaseU2_D7`!), **`u4_k3_claimC_Uge2_clique`** & **`u4_k3_claimD_card_le_two_and_other_le_two`** (reused verbatim in `CaseU3_K3_D7`!), and **`case_U_eq_4_k3_killer`** (`7 ≤ Δ`, reused verbatim in `CaseU4_D7`!).
- **From `LD8` (read-only):**
  - `LD8.CommonP3u`: `false_of_six_cycle_nodup`, `false_of_six_cycle_ld8`, `P3_plus_u_C6`, `p3_plus_u_trigger`.
  - `LD8.P5FreeConn` & `LD8.P5Free`: `IsP4Free`, `IsP5Free`, **`conn_p4free_edges_le_pred`** (reused verbatim in `ExtR3_Nbhd`!), `c6free_neighbor_p5free`.
  - `LD8.CaseU_Le2_Tools` & `LD8.CaseU_Le2_D8`: `c6free_bipartite_NR_bound` (corrected `PDREV` Tool (2)!), `c6free_R_card_one_p3free`, `card_edgeFinset_decomp_at_vertex`, `c6free_card_edges_le_h8` (`h7 3 = 14`), `case_U_le_2_d8` (`8 ≤ Δ` dispatch).
  - `LD8.CaseU5_SumExact`, `LD8.CaseU5_N43`, `LD8.CaseU5_N2`: `nonEdgeCount_eq_zero_iff`, `nonEdgeCount_pair`, `u5_compl_nbr_sum_bound_exact`, `u5_min_ex_le_one_of_B_ge_two`, **`u5_case_B_card_one_p3u`** (already proved `≤ 4, ≤ 5` for $\Delta \ge 7$!), `two_le_nonEdgeCount_of_nonAdj`, `u5_degIn_le_of_nonAdj_pair`, `u5_degIn_le1_of_nonAdj_triple`, `u5_degIn_le3_of_nonAdj`, `u5_N2_extract_AB`.
  - `LD8.ExtR3` & `LD8.FiveVertGe7`: `HasP5In`, `hasP5In_no_common_ext_nbr`, `ExtR3Props`, `extR3_vertex_cover_criterion`, `ContainsF1`, `ContainsF2`, `extR3_F1_props`, `extR3_F2_props`, `IsK4Pendant`, `IsK2Join3K1`, `classify_five_vert_ge7_edges`.
  - `LD8.CaseU3_D8`, `LD8.CaseU4_Cases_D8`, `LD8.CaseU4_D8`: `case_U_eq_3_d8` (`8 ≤ Δ` dispatch), `quad_edge_formula_ld8`, `card_nbr_quad_ld8`, `sum_quad_eq_ld8`, `sum_deg_inter_eq_twice_card_induce_ld8`, `exists_p3_of_card_le_three_edges_ge_two_ld8`, `case_U_eq_4_d8` (`8 ≤ Δ` dispatch).

### 2.2 Minimal Fork Policy & Import Isolation Discipline

- **Zero forks of `CCKP43`, `LD3`, `LD10`, or `LD8`:** Every new theorem lives in namespace `LD7` with fresh `_d7` names.
- **`Δ ≥ 8` fast-path delegation:** `CaseU01_D7`, `CaseU2_D7`, `CaseU3_D7`, and `CaseU4_D7` each handle `8 ≤ Δ` in one line via verified `LD8.case_U_le_2_d8` / `LD8.case_U_eq_3_d8` / `LD8.case_U_eq_4_d8`, restricting the new structural work cleanly to `Δ = 7` (where `deg_H(v) ≤ 7` holds!). Only `CaseU5_D7` proves `7 ≤ Δ` directly (uniformly covering all $\Delta \ge 7$).
- **Memory isolation of heavy `.olean` imports (`LD8` `CRITIQUE_1C` `MAJOR-1` lesson):**
  - `LD10.CaseU4_K3` (`2.4 MB` `.olean`) is **NEVER** imported by `CaseU4_K2_D7`, `CaseU4_P3_Rules`, `CaseU4_P3_Sparse`, `CaseU4_P3_K2_2K1`, `CaseU4_P3_Dense`, `ExtR3_Nbhd`, `CaseU01_D7`, or `CaseU2_K4K4`; it is imported **ONLY** by the three lightweight modules `CaseU2_D7` (`~220 LOC`), `CaseU3_K3_D7` (`~190 LOC`), and the thin dispatcher `CaseU4_D7` (`~140 LOC`).
  - `LD8.CaseU4_D8` (`4.5 MB` transitive `CaseU4_Algebra_D8`) is imported **ONLY** by the thin `~140`-LOC dispatcher `CaseU4_D7`.
  - `LD8.CaseU3_D8` is imported **ONLY** by the thin `~120`-LOC dispatcher `CaseU3_D7`.

### 2.3 Module Dependency DAG (`LD7`, 19 Modules — Strictly Acyclic)

```text
  [Read-only upstream: CCKP43, LD3, LD10, LD8]
       │
       ├──► (1) Common2K2 ───────────────────────────────────────────────┐
       │         │                                                       │
       │         ▼                                                       │
       │    (2) CaseU5_N43_D7                                            │
       │         │                                                       │
       │         ▼                                                       │
       │    (3) CaseU5_N2_D7                                             │
       │         │                                                       │
       │         ▼                                                       │
       │    (4) CaseU5_D7  (Thm. D3 + Cor. D4 IsExtR3Free)               │
       │         ├──────────────────────────┐                            │
       │         ▼                          ▼                            │
       │    (5) ExtR3_Nbhd             (10) CaseU3_TriFree_D7            │
       │         ├──────────────┐           │                            │
       │         ▼              ▼           │                            │
       │    (6) CaseU01_D7  (7) CaseU2_K4K4 │                            │
       │         │   │          │           │                            │
       │         │   ▼          ▼           │                            │
       │         │  (8) CaseU2_D7           │                            │
       │         │   (imp LD10.CaseU4_K3)   │                            │
       │         │                          │                            │
       │         │   (9) CaseU3_K3_D7       │                            │
       │         │    (imp LD10.CaseU4_K3)  │                            │
       │         │          │               │                            │
       │         ▼          ▼               ▼                            │
       │        (11) CaseU3_D7  (imp LD8.CaseU3_D8)                      │
       │                                                                 ▼
       ├──► (12) CaseU4_K2_D7                          (13) CaseU4_P3_Rules
       │         │                                       ├──► (14) CaseU4_P3_Sparse
       │         │                                       ├──► (15) CaseU4_P3_K2_2K1
       │         │                                       └──► (16) CaseU4_P3_Dense
       │         │                                             │    │    │
       │         └─────────────────────┬───────────────────────┴────┴────┘
       │                               ▼
       │                         (17) CaseU4_D7 (imp LD10.CaseU4_K3, LD8.CaseU4_D8)
       │                               │
       └───────────────────────────────┴──► (18) Main (imp 4,6,8,11,17 + LD3.TutteBerge)
                                                 │
                                                 ▼
                                            (19) Sanity (imp 18, 7)
```

### 2.4 Topological Build Order, Realistic LOC, and Peak Memory Budget (`≤ 420` LOC, `≤ 250 MB`)

Calibrated directly against verified `LD8` (`20` modules, `37–421` LOC, peak `242 MB`, `1–14 s`/module in `ld8/BUILD_REPORT.md` & `ld8/VERIFY_1C.md`):

| # | Module (`LD7.*`) | Direct `LD7` / Key Upstream Imports | Est. LOC | Est. Peak RSS | Est. Wall |
|---:|---|---|---:|---:|---:|
| 1 | `Common2K2` | `LD8.CommonP3u`, `LD3.CommonC6` | ~160 | ~165 MB | ~3 s |
| 2 | `CaseU5_N43_D7` | `Common2K2`, `LD8.CaseU5_SumExact`, `LD8.CaseU5_N43` | ~310 | ~225 MB | ~8 s |
| 3 | `CaseU5_N2_D7` | `CaseU5_N43_D7`, `LD8.CaseU5_N2` | ~340 | ~230 MB | ~10 s |
| 4 | `CaseU5_D7` | `CaseU5_N2_D7`, `LD8.ExtR3`, `LD8.FiveVertGe7`, `LD3.CaseU5_Accounting` | ~230 | ~210 MB | ~4 s |
| 5 | `ExtR3_Nbhd` | `CaseU5_D7`, `LD8.P5FreeConn`, `LD8.P5Free`, `LD8.CaseU_Le2_Tools` | ~370 | ~225 MB | ~5 s |
| 6 | `CaseU01_D7` | `ExtR3_Nbhd`, `LD8.CaseU_Le2_D8` | ~370 | ~235 MB | ~6 s |
| 7 | `CaseU2_K4K4` | `ExtR3_Nbhd` | ~360 | ~225 MB | ~5 s |
| 8 | `CaseU2_D7` | `CaseU2_K4K4`, `CaseU01_D7`, `LD10.CaseU4_K3` | ~220 | ~220 MB | ~4 s |
| 9 | `CaseU3_K3_D7` | `LD10.CaseU4_K3`, `LD3.CommonC6` | ~190 | ~210 MB | ~4 s |
| 10 | `CaseU3_TriFree_D7` | `CaseU5_D7`, `LD3.CaseU4` | ~310 | ~220 MB | ~5 s |
| 11 | `CaseU3_D7` | `CaseU3_K3_D7`, `CaseU3_TriFree_D7`, `CaseU01_D7`, `LD8.CaseU3_D8` | ~120 | ~215 MB | ~3 s |
| 12 | `CaseU4_K2_D7` | `LD8.CaseU4_Cases_D8`, `LD8.CommonP3u`, `LD3.CaseU4` | ~350 | ~230 MB | ~8 s |
| 13 | `CaseU4_P3_Rules` | `Common2K2`, `LD8.CaseU4_Cases_D8`, `LD3.CaseU4` | ~360 | ~225 MB | ~5 s |
| 14 | `CaseU4_P3_Sparse` | `CaseU4_P3_Rules` | ~290 | ~225 MB | ~6 s |
| 15 | `CaseU4_P3_K2_2K1` | `CaseU4_P3_Rules` | ~310 | ~230 MB | ~7 s |
| 16 | `CaseU4_P3_Dense` | `CaseU4_P3_Rules` | ~300 | ~230 MB | ~6 s |
| 17 | `CaseU4_D7` | `CaseU4_K2_D7`, `CaseU4_P3_{Sparse,K2_2K1,Dense}`, `LD10.CaseU4_K3`, `LD8.CaseU4_D8` | ~140 | ~220 MB | ~3 s |
| 18 | `Main` | `CaseU01_D7`, `CaseU2_D7`, `CaseU3_D7`, `CaseU4_D7`, `CaseU5_D7`, `LD3.TutteBerge` | ~100 | ~185 MB | ~2 s |
| 19 | `Sanity` | `Main`, `CaseU2_K4K4` | ~350 | ~210 MB | ~4 s |
| **Total / Max** | **19 modules** | **All `≤ 370` LOC (`50`-LOC buffer under `420`)** | **~5,180** | **Peak ~235 MB** | **~98 s** |

---

## 3. Per-Module Lemma List & Proof Strategies

Every module below uses `open scoped Classical` inside `namespace LD7` (except `Main.lean` public theorems and `Sanity.lean` computable `hairyK5Delta_d7`, which live outside `open scoped Classical`), uses **targeted Mathlib imports only**, never calls `Finset.card_eq_five` (extracting $5$-element sets via `Finset.card_eq_succ` + `Finset.card_eq_four` or iterated `Finset.card_pos` + `Finset.card_erase_of_mem`), and uses **zero** `interval_cases`, **zero** `native_decide`, and **zero** large-type `decide`.

### 3.1 Modules 1–11 (Barriers 1–4: $|U| = 5$, `ExtR3`, $|U| \in \{0, 1\}$, $|U| = 2$, $|U| = 3$)

#### Module 1: `LD7/Common2K2.lean` (`~160` LOC, Est. `≤ 165 MB`)
- **Imports:** `LD8.CommonP3u`, `LD3.CommonC6`.
- **Declarations & Proof Strategies:**
  1. `theorem twoK2_C6` (`PROOF_1D_D7.md` Lemma D1(1)): Given `Disjoint U I₀`, pairwise distinct `a₁, b₁, a₂, b₂ ∈ U` with `G.Adj a₁ b₁`, `G.Adj a₂ b₂`, `2 ≤ ((G.neighborFinset a₁ ∩ I₀) ∩ (G.neighborFinset a₂ ∩ I₀)).card`, `1 ≤ ((G.neighborFinset b₁ ∩ I₀) ∩ (G.neighborFinset b₂ ∩ I₀)).card`, derive `False` from `hC6 : IsC6Free G`. *Strategy:* Pick `y` via `Finset.card_pos` (`Card.lean:78`), then pick `x` from `erase y` via `Finset.card_erase_of_mem` (`Card.lean:152`), and close with `LD8.false_of_six_cycle_ld8` (`LD8/CommonP3u.lean:29`) on `(a₁, b₁, y, b₂, a₂, x)`.
  2. `theorem twoK2_trigger` (`PROOF_1D_D7.md` Lemma D1(2)): Step 5 wrapper invoking `LD3.step5_bipartite_C6_common_nbrs` (`LD3/CommonC6.lean:124`) on `¬G.Adj a₁ a₂` (`max (g a₁) (g a₂) + 3 ≤ Δ`) and `¬G.Adj b₁ b₂` (`max (g b₁) (g b₂) + 2 ≤ Δ`), then `twoK2_C6`.
  3. `theorem comp_tri_C6` (`PROOF_1D_D7.md` Lemma D16 Rule M4): Given `Disjoint U I₀`, pairwise distinct `a, b, c ∈ U`, `3 ≤ |(S_a^0 ∩ S_b^0)|`, `2 ≤ |(S_a^0 ∩ S_c^0)|`, `2 ≤ |(S_b^0 ∩ S_c^0)|`, derive `False` from `hC6`. *Strategy:* Pick `x ∈ S_b^0 ∩ S_c^0`, `y ∈ (S_a^0 ∩ S_c^0).erase x`, `z ∈ ((S_a^0 ∩ S_b^0).erase x).erase y`, then `LD8.false_of_six_cycle_ld8` on `(a, z, b, x, c, y)`.
  4. `theorem comp_tri_trigger`: Step 5 wrapper for `g a ≤ g b`, `g b ≤ g c`, `g b + 4 ≤ Δ`, `g c + 3 ≤ Δ` (at `Δ = 7`: `g b ≤ 3 ∧ g c ≤ 4`), invoking `LD3.step5_bipartite_C6_common_nbrs` three times + `comp_tri_C6`.

#### Module 2: `LD7/CaseU5_N43_D7.lean` (`~310` LOC, Est. `≤ 225 MB`)
- **Imports:** `LD7.Common2K2`, `LD8.CaseU5_SumExact`, `LD8.CaseU5_N43`.
- **Declarations & Proof Strategies:**
  1. `def HasU5P3W_d7 G U ex : Prop`: `∃ c ∈ U, d_c ≤ 2 ∧ ∃ a ∈ U, ∃ b ∈ U, ... ∧ max (f c) (f a) + max (f c) (f b) ≤ d_c + 4`.
  2. `def HasU5P3U_d7 G U ex : Prop`: `∃ u a w b ∈ U, ... ∧ max (f u) (f a) ≤ 4 ∧ max (f u) (f b) ≤ 5`.
  3. `def HasU52K2_d7 G U ex : Prop`: `∃ a₁ b₁ a₂ b₂ ∈ U, ... ∧ G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧ ¬G.Adj a₁ a₂ ∧ ¬G.Adj b₁ b₂ ∧ max (f a₁) (f a₂) ≤ 4 ∧ max (f b₁) (f b₂) ≤ 5`.
  4. `theorem u5_case_B_ge2_N4_d7` (`PROOF_1D_D7.md` Lemma D2 Subcase 1): Uses `LD8.u5_compl_nbr_sum_bound_exact` (`LD8/CaseU5_SumExact.lean:76`) + `LD8.two_le_nonEdgeCount_of_nonAdj` (`LD8/CaseU5_N43.lean:35`). Extracts `N = {a, b, x₃, x₄}` via `Finset.card_eq_four` (`Card.lean:795`), proves `f c ≤ f a`, `1 ≤ f a`, `f b ≤ 4`, kills `5 ≤ f x₃` and `6 ≤ f x₄` via `HasU5P3U_d7`, forces `G[N]` $P_3$-free (`≤ 2` edges) and exact `2K₂` with `f = (2, 3, 3, 3)` $\implies$ `HasU52K2_d7`.
  5. `theorem u5_case_B_ge2_N3_d7` (`PROOF_1D_D7.md` Lemma D2 Subcase 2): Extracts `N = {a, b, x₃}` (`Finset.card_eq_three`, `Card.lean:789`) and `R = {r}` (`Finset.card_eq_one`, `Card.lean:680`). Proves `f c ≤ f a`, `f b ≤ 4`, and dispatches `nonEdgeCount G N N ∈ {0, 2, 4}` (`|E_in| ∈ {0, 1, 2}`): `0, 2 → HasU5P3U_d7`; `4` forces `f = (3, 3, 3), e_c = e_r = 0`, splitting on `|N_G(r) ∩ N| ≥ 2` (`HasU5P3U_d7`) vs. `≤ 1` (`HasU52K2_d7` on `(c, r, u, v)`).

#### Module 3: `LD7/CaseU5_N2_D7.lean` (`~340` LOC, Est. `≤ 230 MB`)
- **Imports:** `LD7.CaseU5_N43_D7`, `LD8.CaseU5_N2`.
- **Declarations & Proof Strategies:**
  1. `theorem u5_case_B_ge2_N2_ord2_d7` (`PROOF_1D_D7.md` Lemma D2 Subcase 3 Ordering (ii)): Reuses `LD8.u5_N2_extract_AB` (`LD8/CaseU5_N2.lean:69`), `LD8.u5_degIn_le_of_nonAdj_pair` (`LD8/CaseU5_N2.lean:13`), `LD8.nonEdgeCount_pair` (`LD8/CaseU5_SumExact.lean:30`). Proves `e_c = 0` (contradicting `|B| ≥ 2` if `e_c = 1`), handles `6 ≤ f b` (`HasU5P3W_d7` at `r_i`), handles `f b ≤ 5` with `G.Adj a b` (`HasU52K2_d7` on `(c, r_i, a, b)` or `(c, r_i, b, a)`), and handles `¬G.Adj a b` (`HasU5P3W_d7` at `r_i` or `HasU52K2_d7` on `(c, r₁, a, r₂)` in `C₄ ⊔ K₁`).
  2. `theorem u5_case_B_ge2_N2_ord3_d7` (`PROOF_1D_D7.md` Lemma D2 Subcase 3 Ordering (iii)): Splits `e_c = 1` (proves `G.Adj r₁ r₂`, `e_{r₁} = e_{r₂} = 0`, `¬G.Adj a r₁ ∧ ¬G.Adj a r₂`, gives `HasU5P3U_d7` at `(a, c, r₁, r₂)`) vs. `e_c = 0` (splits `¬G.Adj a r₁ ∧ ¬G.Adj a r₂ → HasU5P3U_d7` at `(a, r₁, c, r₂)`, else `d_a = 1, e_a = 0, ¬G.Adj a b → HasU5P3W_d7` at `(a, c, r_i)`).

#### Module 4: `LD7/CaseU5_D7.lean` (`~230` LOC, Est. `≤ 210 MB`)
- **Imports:** `LD7.CaseU5_N2_D7`, `LD8.ExtR3`, `LD8.FiveVertGe7`, `LD3.CaseU5_Accounting`, `LD3.TutteBergeEasy`.
- **Declarations & Proof Strategies:**
  1. `theorem u5_algebraic_d7` (`PROOF_1D_D7.md` Lemma D2): Picks `c ∈ B` via `Finset.exists_min_image` (`Max.lean:534`), applies `LD8.u5_min_ex_le_one_of_B_ge_two` (`LD8/CaseU5_SumExact.lean:168`), dispatches `|N| ∈ {4, 3, 2}` to Modules 2–3.
  2. `theorem case_U_eq_5_d7_of_del0` & `theorem case_U_eq_5_d7` (`PROOF_1D_D7.md` Theorem D3): Applies `LD3.step4_u5_accounting` (`LD3/CaseU5_Accounting.lean:57`); `B = ∅ → LD3.case_U5_compl_maxdeg_le_one` (`LD3/CaseU5_Accounting.lean:208`, `6 ≤ Δ`); `|B| = 1 → LD8.u5_case_B_card_one_p3u` (`LD8/CaseU5_SumExact.lean:235`, already `≤ 4, ≤ 5`!) + `LD8.p3_plus_u_trigger` (`LD8/CommonP3u.lean:89`); `|B| ≥ 2 → u5_algebraic_d7` + `LD3.u5_p3weak_trigger` (`LD3/CaseU5_Accounting.lean:415`, `7 ≤ Δ`) / `LD8.p3_plus_u_trigger` / `LD7.twoK2_trigger`.
  3. `def IsExtR3Free {W : Type*} [Fintype W] (F : SimpleGraph W) : Prop`: `∀ C₀ : Finset W, C₀.card = 5 → (F.induce (C₀ : Set W)).edgeFinset.card ≤ 7 ∧ ¬ContainsF1 F C₀ ∧ ¬ContainsF2 F C₀`.
  4. `lemma isExtR3Free_induce`: `IsExtR3Free H → IsExtR3Free (H.induce s)` (10-line map of `5`-sets via `Finset.map`).
  5. `theorem extR3_forbidden_d7` (`PROOF_1D_D7.md` Corollary D4): Under `7 ≤ Δ` and `5 * Δ - 9 ≤ S.card`, proves `IsExtR3Free (edgeInducedGraph G S hS.1)` directly from `LD8.classify_five_vert_ge7_edges` (`LD8/FiveVertGe7.lean:336`), `LD8.extR3_F1_props` (`LD8/ExtR3.lean:202`), `LD8.extR3_F2_props` (`LD8/ExtR3.lean:307`), `LD8.extR3_vertex_cover_criterion` (`LD8/ExtR3.lean:117`), and `case_U_eq_5_d7_of_del0`.

#### Module 5: `LD7/ExtR3_Nbhd.lean` (`~370` LOC, Est. `≤ 225 MB`)
- **Imports:** `LD7.CaseU5_D7`, `LD8.P5FreeConn`, `LD8.P5Free`, `LD8.CaseU_Le2_Tools`.
- **Declarations & Proof Strategies:**
  1. `lemma extR3_four_set_edges_le_three` (`PROOF_1D_D7.md` Lemma D5(1)): For `v : W`, `S₀ ⊆ F.neighborFinset v`, `S₀.card = 4`, adding `v` gives a `5`-set (`Finset.card_insert_of_notMem`), so `4 + |E(F[S₀])| ≤ 7`.
  2. `lemma extR3_conn_edges_le_pred` (`PROOF_1D_D7.md` Lemma D5(2)): For connected `P₅`-free `K` on `m ≠ 3` vertices (`m ≥ 4`) with all `4`-subsets having `≤ 3` edges, proves `K.edgeFinset.card + 1 ≤ Fintype.card W`. *Strategy:* `m = 4`: immediate; `m ≥ 5, IsP4Free K`: verbatim `LD8.conn_p4free_edges_le_pred` (`LD8/P5FreeConn.lean:89`); `m ≥ 5` with `P₄`: replicate the 25-line Case 2 partition (`S₀ = {a,b,c,d}`, every `z ∉ S₀` has `deg_K(z) = 1`, `|E(K[S₀])| ≤ 3`).
  3. `theorem extR3_nbhd_edges_le` (`PROOF_1D_D7.md` Lemma D5(3)): Sums over `c : (F.induce N).ConnectedComponent` (same pattern as `LD8/P5Free.lean:45–130` using `ConnectedComponent.maximal_connected_induce_supp`, `Connected.lean:691`, and `LD8.c6free_neighbor_p5free`, `LD8/P5Free.lean:164`): proves `d % 3 ≠ 0 → |E(F[N])| + 1 ≤ d`, AND at `d = 6`: `|E(F[N])| ≤ 5 ∨ (|E(F[N])| = 6 ∧ ∃ T₁ T₂ : Finset W, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = N ∧ T₁.card = 3 ∧ T₂.card = 3 ∧ IsTri F T₁ ∧ IsTri F T₂)`.
  4. `theorem extR3_nr_indep` (`PROOF_1D_D7.md` Lemma D6(1)): If `3 ≤ (F.neighborFinset r ∩ F.neighborFinset v).card` (`r ∉ insert v N`), then `∀ x ∈ A(r), ∀ y ∈ A(r), ¬F.Adj x y` (else pick `z ∈ (A(r).erase x).erase y`, build `ContainsF2 F {v, r, x, y, z}`, contradict `IsExtR3Free F`).
  5. `theorem extR3_k3_cap` (`PROOF_1D_D7.md` Lemma D6(2)): If `T ⊆ N` is a `K₃` in `F`, then `(F.neighborFinset r ∩ T).card ≤ 1` (else `C₀ = {v, r} ∪ T` has `≥ 8` edges, contradicting `IsExtR3Free F`).
  6. `def IsP3Clique F R Q : Prop` and `theorem c6free_p3_clique_nr_bound` (`PROOF_1D_D7.md` Lemma D7): Proves `∑ r ∈ Q, |A(r)| ≤ max Q.card M` via `Q⁺ := Q.filter (fun r => (A r).Nonempty)` and `LD8.false_of_six_cycle_ld8` on `(v, w₁, r₁, r₃, r₂, w₂)`.

#### Module 6: `LD7/CaseU01_D7.lean` (`~370` LOC, Est. `≤ 235 MB`)
- **Imports:** `LD7.ExtR3_Nbhd`, `LD8.CaseU_Le2_D8`.
- **Declarations & Proof Strategies:**
  1. `def h7 : ℕ → ℕ | 0 => 0 | 1 => 3 | 2 => 7 | 3 => 14 | 4 => 18 | _ => 25`, `lemma h7_superadditive`, `lemma h7_mono`.
  2. `private lemma c6free_extR3_le9_edges_le_18` (`PROOF_1D_D7.md` Lemma D8 `t = 4`): Picks max-degree vertex `v` (`Finset.exists_max_image`, `Max.lean:528`), splits `d ≤ 4` (`SimpleGraph.sum_degrees_eq_twice_card_edges`, `DegreeSum.lean:102`), `d = 5` (`LD8.c6free_bipartite_NR_bound` + `c6free_p3_clique_nr_bound` on `K₃`), `d = 6` (`2K₃ → extR3_k3_cap`; `1 ≤ |E(F[N])| ≤ 5 → extR3_nr_indep` giving `e(N, R) ≤ 6`), `d = 7` (`LD8.c6free_R_card_one_p3free`, `LD8/CaseU_Le2_Tools.lean:156`).
  3. `private lemma c6free_extR3_le11_edges_le_25` (`PROOF_1D_D7.md` Lemma D8 `t = 5`): Splits `d ≤ 4`, `d = 5` (for `|E(R)| ∈ {6, 7}`: max-degree `r₀ ∈ R`, `Q = N_R(r₀)`, uses `LD8.classify_five_vert_ge7_edges` to rule out `|E(R)| = 7, k = 3`, and `c6free_p3_clique_nr_bound` on `Q` or `K₄`), `d = 6` (`2K₃` vs `|E(F[N])| ≤ 5`, `c6free_p3_clique_nr_bound` on `K₄` / `K₄ - e`), `d = 7` (`7 + 6 + 9 + 3 = 25`).
  4. `theorem c6free_extR3_card_edges_le_h7` (Lemma D8; delegates `t = 3` directly to `LD8.c6free_card_edges_le_h8`, `LD8/CaseU_Le2_D8.lean:27`!), `theorem delGraph_edges_le_h7`, and `theorem case_U_le_1_d7` (Theorem D9: dispatches `8 ≤ Δ` to `LD8.case_U_le_2_d8`, `Δ = 7` to `delGraph_edges_le_h7`).

#### Module 7: `LD7/CaseU2_K4K4.lean` (`~360` LOC, Est. `≤ 225 MB`)
- **Imports:** `LD7.ExtR3_Nbhd`.
- **Declarations & Proof Strategies:**
  1. `def IsK4DotK4 {W : Type*} [Fintype W] (F : SimpleGraph W) : Prop`: `Fintype.card W = 7 ∧ F.edgeFinset.card = 12 ∧ ∃ v₀ : W, ∃ T₁ T₂ : Finset W, v₀ ∉ T₁ ∧ v₀ ∉ T₂ ∧ Disjoint T₁ T₂ ∧ insert v₀ (T₁ ∪ T₂) = Finset.univ ∧ T₁.card = 3 ∧ T₂.card = 3 ∧ (∀ x ∈ T₁ ∪ T₂, F.Adj v₀ x) ∧ (∀ x ∈ T₁, ∀ y ∈ T₁, x ≠ y → F.Adj x y) ∧ (∀ x ∈ T₂, ∀ y ∈ T₂, x ≠ y → F.Adj x y)`.
  2. `lemma c6free_extR3_le6_lt12` (`PROOF_1D_D7.md` Lemma D10 Case 1): `d ≤ 3` (handshake), `d = 4` (`extR3_nr_indep` at `|A(r₁)| = 4`), `d = 5` (`extR3_nbhd_edges_le`).
  3. `lemma c6free_extR3_7_d4_contra` (`PROOF_1D_D7.md` Lemma D10 Case 3): `e(N, R) ≤ 4` via `extR3_nr_indep` + Tool (2) disjointness, forcing `(|A(r₁)|, |A(r₂)|) ∈ {(3, 1), (2, 2)}`; kills `(3, 1)` via `deg(x) = 4` + `(v₀, a, r₂, r₁, b, x)` and `(2, 2)` via the 5-line unified `e ∈ {A(r₁), A(r₂)}` bound (`|E(F[N])| ≤ 2 < 3`).
  4. `lemma c6free_extR3_7_d5_contra` (`PROOF_1D_D7.md` Lemma D10 Case 4): `|A(r₁)| = 4` via `LD8.c6free_R_card_one_p3free`; `|A(r₁)| = 5` via `extR3_nr_indep`; `|A(r₁)| = 3` via `extR3_nr_indep` + explicit `C₆`'s `(v₀, a₃, r₁, a₁, x, y)` (forbidding `xy ∈ E`) and `(v₀, a₃, r₁, a₂, b, a₁)` (forbidding `deg_A(b) ≥ 2`).
  5. `theorem c6free_extR3_le7_ge12_is_K4dotK4` (`PROOF_1D_D7.md` Lemma D10): Combines Cases 1–4 with `d = 6` (`extR3_nbhd_edges_le` at `d = 6`).

#### Module 8: `LD7/CaseU2_D7.lean` (`~220` LOC, Est. `≤ 220 MB`)
- **Imports:** `LD7.CaseU2_K4K4`, `LD7.CaseU01_D7`, `LD10.CaseU4_K3`.
- **Declarations & Proof Strategies:**
  1. `lemma exists_unique_comp_le7_of_del_ge12` (`PROOF_1D_D7.md` Theorem D11 Step 1): Uses `2 * h7 t ≤ 7 * t` for `t ≤ 2` + `LD3.card_edgeFinset_delGraph_eq_sum_components` (`LD3/TutteBergeEasy.lean:213`) to extract a unique `t_{C₀} = 3` component `C₀ ⊆ V \ U` (`|C₀| ≤ 7`, `|E(H[C₀])| = |E(H - U)| ≥ 12`).
  2. `lemma u2_k4dotk4_contra_d7` (`PROOF_1D_D7.md` Theorem D11 Steps 2–3): Exact saturation (`H.degree u_i = 7 = G.degree u_i → H.neighborFinset u_i = G.neighborFinset u_i` via `Finset.eq_of_subset_of_card_le`, `Card.lean:282`); `G.degree v₀ ≤ 7` picks `u₂` with `¬G.Adj u₂ v₀`; explicit `C₆` `(u₂, a, a', v₀, b', b)` forces `u₂` to miss `T₁` or `T₂` (say `T₂`), giving `|N_H(u₂) ∩ ((univ \ U) \ T₂)| ≥ 4 ≥ 2` and contradicting verbatim **`LD10.u4_k3_claimA_nonempty_C0_nbr`** (`LD10/CaseU4_K3.lean:381`)!
  3. `theorem case_U_eq_2_d7` (`PROOF_1D_D7.md` Theorem D11): Dispatches `8 ≤ Δ` to `LD8.case_U_le_2_d8` and `Δ = 7` to Steps 1–2.

#### Module 9: `LD7/CaseU3_K3_D7.lean` (`~190` LOC, Est. `≤ 210 MB`)
- **Imports:** `LD10.CaseU4_K3`, `LD3.CommonC6`.
- **Declarations & Proof Strategies:**
  1. `theorem u3_has_triangle_d7` (`PROOF_1D_D7.md` Lemma D12): Given `U.card = 3`, `Δ = 7`, `|E(H - U)| ≤ 7`, and any `H`-triangle `{p, q, r} ⊆ V \ U`, sets `I_T := (Finset.univ \ U) \ {p, q, r}`, `Uge2 := U.filter (fun x => 2 ≤ (H.neighborFinset x ∩ I_T).card)`. Applies verbatim **`LD10.u4_k3_claimC_Uge2_clique`** (`LD10/CaseU4_K3.lean:560`) and **`LD10.u4_k3_claimD_card_le_two_and_other_le_two`** (`LD10/CaseU4_K3.lean:725`), partitions `E(H)` via `LD3.card_edgeFinset_add_induce_eq` (`LD3/CommonC6.lean:262`), and checks `Uge2.card ∈ {0, 1, 2}` (`≤ 22, 23, 23 ≤ 25`).

#### Module 10: `LD7/CaseU3_TriFree_D7.lean` (`~310` LOC, Est. `≤ 220 MB`)
- **Imports:** `LD7.CaseU5_D7`, `LD3.CaseU4`.
- **Declarations & Proof Strategies:**
  1. `lemma u3_trifree_unique_comp_ge5`: If `H - U` is triangle-free with `compHalfSum H U ≤ 2` and `|E(H - U)| ≥ 5`, every `t_C ≤ 1` component has `≤ 2 * t_C` edges (`∑ ≤ 4 < 5`), forcing a unique component `W` (`|W| ∈ {4, 5}`, `|E(H[W])| ≥ 5`).
  2. `lemma u3_trifree_vc2_contra`: If `∃ x₀ ∈ W, 3 ≤ (H.neighborFinset x₀ ∩ W).card`, triangle-freeness makes `A := H.neighborFinset x₀ ∩ W` independent in `H[W]`, so `T := W \ A` has `T.card ≤ 2`; extending `T` inside `W` (`Finset.exists_subset_card_eq`, `Card.lean:664`) to `T'` of card `2` gives `U' := U ∪ T'` (`U'.card = 5`, `|E(H - U')| = 0`), closed by `LD7.case_U_eq_5_d7_of_del0`.
  3. `lemma u3_trifree_c5_contra`: If `∀ x ∈ W, (H.neighborFinset x ∩ W).card ≤ 2`, handshake forces `W.card = 5`, `|E(H[W])| = 5`, `2`-regular `C₅ = (w₀, w₁, w₂, w₃, w₄)`; `LD8.hasP5In_no_common_ext_nbr` (`LD8/ExtR3.lean:52`) forces `c_u ≤ 2` for all `u ∈ U`; exact saturation gives `N_H(u) = N_G(u)`, `G[U] = 3K₁`; `LD3.u4_triple_inter_bound` (`LD3/CaseU4.lean:271`) + `LD3.K33_contains_C6` (`LD3/CommonC6.lean:17`) yield `False`.
  4. `theorem u3_trifree_dichotomy_d7` (`PROOF_1D_D7.md` Lemma D13).

#### Module 11: `LD7/CaseU3_D7.lean` (`~120` LOC, Est. `≤ 215 MB`)
- **Imports:** `LD7.CaseU3_K3_D7`, `LD7.CaseU3_TriFree_D7`, `LD7.CaseU01_D7`, `LD8.CaseU3_D8`.
- **Declarations & Proof Strategies:**
  1. `theorem case_U_eq_3_d7` (`PROOF_1D_D7.md` Theorem D14): `if h8 : 8 ≤ Δ` → `LD8.case_U_eq_3_d8` (`LD8/CaseU3_D8.lean:377`); else `Δ = 7`, `|E(H - U)| ≤ h7 2 = 7` via `delGraph_edges_le_h7`, split `by_cases` on `∃ p q r ∈ V \ U` forming an `H`-triangle → `u3_has_triangle_d7` vs. `u3_trifree_dichotomy_d7`.

### 3.2 Modules 12–19 (Barrier 5: $|U| = 4$, `Main`, `Sanity`)

#### Module 12: `LD7/CaseU4_K2_D7.lean` (`~350` LOC, Est. `≤ 230 MB`)
- **Imports:** `LD8.CaseU4_Cases_D8`, `LD8.CommonP3u`, `LD3.CaseU4`. *(Does NOT import `LD10.CaseU4_K3`!)*
- **Declarations & Proof Strategies:**
  1. `theorem u4_le1_edge_algebraic_d7` (`PROOF_1D_D7.md` Lemma D15): Pure algebraic core on `U.card = 4`, `∀ x ∈ U, c x ≤ 2`, `|E(G[U])| + ∑ x ∈ U, ex x ≤ 3`.
     - *Case 1 (`B.card = 1`):* Extracts `B = {u}` (`Finset.card_eq_one`, `Card.lean:680`) and `U \ {u} = {a, b, w}` (`Finset.card_eq_three`, `Card.lean:789`), uses `LD8.sum_deg_inter_eq_twice_card_induce_ld8` (`LD8/CaseU4_Cases_D8.lean:259`) to force `|E| = 3, e = 0, d_u = 0, d_a = d_b = d_w = 2`, giving `P3+u` with `≤ 4, ≤ 4`.
     - *Case 2 (`2 ≤ B.card`):* Defines `B_ok := B.filter (fun x => d x + c x + 2 * ex x ≤ 4)`, proves `B_ok.Nonempty` by contradiction (`|E| + e ≥ 4 > 3`), picks `c ∈ B_ok` maximizing `4 * (d x + c x) + (3 - ex x)` via `Finset.exists_max_image` (`Max.lean:528`), picks `a, b ∈ N` minimizing `g` via `LD10.exists_two_min_image` (`LD10/CaseU5_SumBound.lean:17`), and proves `M_a + M_b ≤ d c + c c + 4` across Orderings (i)–(iii) verbatim as in `PROOF_1D_D7.md` §6.2.
  2. `theorem u4_le1_edge_contra_d7`: Given `Δ = 7`, `C₀.card ≤ 2`, `|E(H[C₀])| ≤ 1`, and `26 ≤ S.card`, applies `LD3.k3_u4_accounting` (`LD3/CaseU4.lean:124`) + `u4_le1_edge_algebraic_d7`, closing Outcome (1) via `LD8.p3_plus_u_trigger` (`LD8/CommonP3u.lean:89`) and Outcome (2) via `LD3.u4_triple_inter_bound` (`LD3/CaseU4.lean:271`) + `LD3.P3_weak_C6` (`LD3/CommonC6.lean:46`).

#### Module 13: `LD7/CaseU4_P3_Rules.lean` (`~360` LOC, Est. `≤ 225 MB`)
- **Imports:** `LD7.Common2K2`, `LD8.CaseU4_Cases_D8`, `LD3.CaseU4`. *(Does NOT import `LD10.CaseU4_K3`!)*
- **Declarations & Proof Strategies:**
  1. `structure U4P3Ctx` (bundles `G, S, hS, hC6, hdeg7, U, C₀, p, q, r, I₀, ex, rxC₀` + exact `k3_u4_accounting` invariants at `Δ = 7`: `|E(G[U])| + ∑ ex ≤ 4`, `C₀ = {p, q, r}`, `H.Adj p q`, `H.Adj q r`, `|S_x^0| + d_x + c_x ≤ 7`, `|N_x^0| + g(x) = 7 + rxC₀ x`). Using a light `structure` keeps all Rule & Graph signatures concise (~3 lines instead of 20 arguments) and avoids repetitive term elaboration!
  2. `lemma u4_p3_rule_M1` (`P3_weak`), `u4_p3_rule_M2` (`P3+u`), `u4_p3_rule_M3` (`2K2`), `u4_p3_rule_M4` (`comp_tri_C6`): thin 5-line wrappers around `LD3.P3_weak_C6`, `LD8.p3_plus_u_trigger`, `LD7.twoK2_trigger`, `LD7.comp_tri_trigger`.
  3. `lemma u4_p3_rule_P1`, `u4_p3_rule_P2`, `u4_p3_rule_P3`, `u4_p3_rule_P4`, `u4_p3_rule_P5`, `u4_p3_rule_P6` (`PROOF_1D_D7.md` Lemma D16):
     - `P1, P2, P4, P5, P6`: each ~15–20 lines via `LD3.step5_bipartite_C6_common_nbrs` (`P1, P5, P6`) + `LD8.false_of_six_cycle_ld8` (`LD8/CommonP3u.lean:29`).
     - `P3` (`$r_u^{C_0}$`-safe): ~45 lines proving `m_u = ∅ → c_u = 0 ∧ rxC₀ u = 0`, at most one `w ∈ N_u^0` misses `q` (else strong-cliquehood on `pq` and `qr` gives `w₁ p, w₂ r ∈ E(G)` and `C₆ = (u, w₁, p, q, r, w₂)`), then `2 + c_q + (|N_u^0| - 1) ≤ G.degree q ≤ 7`.
  4. `lemma c3_has_c0_edge`: `(G.neighborFinset x ∩ C₀).card = 3 → (G.neighborFinset y ∩ C₀).Nonempty → ∃ a ∈ m_x, ∃ b ∈ m_y, H.Adj a b`.
  5. `inductive FourVertClass (G : SimpleGraph V) (U : Finset V) : Prop` and `theorem classify_four_vert_le4`: classifies any `U.card = 4` with `(G.induce (U : Set V)).edgeFinset.card ≤ 4` into the exact 9 labeled structural witnesses (`Is4K1`, `IsK2_2K1`, `IsP3_K1`, `Is2K2`, `IsK3_K1`, `IsK13`, `IsP4`, `IsC4`, `IsK3Pend`) using `LD8.quad_edge_formula_ld8` (`LD8/CaseU4_Cases_D8.lean:306`) and `LD8.card_nbr_quad_ld8` (`LD8/CaseU4_Cases_D8.lean:277`) — zero `decide`, zero graph isomorphism library!

#### Module 14: `LD7/CaseU4_P3_Sparse.lean` (`~290` LOC, Est. `≤ 225 MB`)
- **Imports:** `LD7.CaseU4_P3_Rules`.
- **Declarations & Proof Strategies (`PROOF_1D_D7.md` Lemma D17 Graphs 1, 3, 4):**
  1. `theorem u4_p3_4k1_contra` (`~75` LOC): Sorts the 4 vertices by `g` (via `by_cases` swaps); `g x₄ ≥ 6 → u4_p3_rule_M4`; two `c = 3` → `u4_p3_rule_P1`; `≤ 1` with `c = 3` → `omega` gives `g x₂ ≤ 3 ∧ g x₃ ≤ 4` → `u4_p3_rule_M4`.
  2. `theorem u4_p3_p3_k1_contra` (`~90` LOC): Orders `g a ≤ g b`; tries `u4_p3_rule_M2` on `(u₃, a, w, b)`; dispatches `g u₃ ≥ 5` (`P3`/`P6`), `g b ≥ 6` (`P3`/`P6`), and `g a ≥ 5 ∧ g b ≥ 5` (`P2`).
  3. `theorem u4_p3_2k2_contra` (`~110` LOC): `max g ≥ 6 → P3/P5`; `all g ≤ 5 →` `P5` forces `(m_{a₀} ∪ m_{a₁}) ∩ (m_{b₀} ∪ m_{b₁}) = ∅`, WLOG `c_{a₀}, c_{a₁} ≤ 1`, failure of `M3` on both pairings forces `g b₀ = g b₁ = 5, c_{b₀} = c_{b₁} = 3, e_{a₀} = 0, m_{a₀} = ∅ → P3`.

#### Module 15: `LD7/CaseU4_P3_K2_2K1.lean` (`~310` LOC, Est. `≤ 230 MB`)
- **Imports:** `LD7.CaseU4_P3_Rules`.
- **Declarations & Proof Strategies (`PROOF_1D_D7.md` Lemma D17 Graph 2):**
  1. `private lemma p3_no_cross_edge_dichotomy` (`~55` LOC): For `M_A, M_B ⊆ {p, q, r}` with no `P₃`-edge and no `(p, r)` bridge between `M_A` and `M_B`, proves `M_A = ∅ ∨ M_B = ∅ ∨ (M_A.card ≤ 1 ∧ M_B.card ≤ 1)`.
  2. `theorem u4_p3_k2_2k1_contra` (`~240` LOC): Orders `g v₀ ≤ g v₁` and `g v₂ ≤ g v₃`, then directly encodes Subcases 2A (`g v₃ ≥ 6`: `P3` + `P6` + `P1` + `M1`), 2B (`g v₁ ≥ 6`: `M4` vs `P3`/`P6`), and 2C (`all g ≤ 5`: `p3_no_cross_edge_dichotomy` splits into `M_A = ∅`, `M_B = ∅`, `all c ≤ 1`, each closed by `P1`/`P3`/`M4`).

#### Module 16: `LD7/CaseU4_P3_Dense.lean` (`~300` LOC, Est. `≤ 230 MB`)
- **Imports:** `LD7.CaseU4_P3_Rules`.
- **Declarations & Proof Strategies (`PROOF_1D_D7.md` Lemma D17 Graphs 5–9):**
  1. `theorem u4_p3_k3_k1_contra` (`~55` LOC): `M2` vs `P2`.
  2. `theorem u4_p3_k13_contra` (`~35` LOC): Sort 3 leaves by `g` → `M2`.
  3. `theorem u4_p3_p4_contra` (`~105` LOC): `max(g p₁, g p₂) = 6 → P6` forces `c p₀ = c p₂ = c p₃ = 0 → M1`; `all g ≤ 5 → M3` vs `P6`.
  4. `theorem u4_p3_c4_contra` (`~55` LOC): `M3` forces adjacent `c = 3` vertices → `P4`.
  5. `theorem u4_p3_k3_pend_contra` (`~40` LOC): `c a ≤ 2 → M2`; `c a = c b = 3 → P2`.

#### Module 17: `LD7/CaseU4_D7.lean` (`~140` LOC, Est. `≤ 220 MB`)
- **Imports:** `LD7.CaseU4_K2_D7`, `LD7.CaseU4_P3_Sparse`, `LD7.CaseU4_P3_K2_2K1`, `LD7.CaseU4_P3_Dense`, `LD10.CaseU4_K3`, `LD8.CaseU4_D8`.
- **Declarations & Proof Strategies:**
  1. `theorem case_U_eq_4_d7` (`PROOF_1D_D7.md` Theorem D18): `if h8 : 8 ≤ Δ` → `LD8.case_U_eq_4_d8` (`LD8/CaseU4_D8.lean:15`); else `Δ = 7`, splits `compHalfSum H U = 0` (`u4_le1_edge_contra_d7` with `C₀ = ∅`) vs. `compHalfSum H U = 1`: applies `LD10.exists_unique_comp_k3_or_le_two` (`LD10/CaseU4_K3.lean:263`):
     - `K₃` → verbatim `LD10.case_U_eq_4_k3_killer (by omega : 7 ≤ Δ)` (`LD10/CaseU4_K3.lean:812`);
     - `|E(H[C₀'])| = 0` → `u4_le1_edge_contra_d7` with `C₀ = ∅`;
     - `|E(H[C₀'])| = 1` → extracts unique edge `s(p, q)` via `Finset.card_eq_one` (`Card.lean:680`), sets `C₀ = {p, q}` (`C₀.card = 2`), calls `u4_le1_edge_contra_d7`;
     - `|E(H[C₀'])| = 2` → extracts `P₃` via verified `LD8.exists_p3_of_card_le_three_edges_ge_two_ld8` (`LD8/CaseU4_Cases_D8.lean:333`), constructs `U4P3Ctx`, calls `classify_four_vert_le4`, and dispatches the 9 branches to Modules 14–16.

#### Module 18: `LD7/Main.lean` (`~100` LOC, Est. `≤ 185 MB`)
- **Imports:** `LD7.CaseU01_D7`, `LD7.CaseU2_D7`, `LD7.CaseU3_D7`, `LD7.CaseU4_D7`, `LD7.CaseU5_D7`, `LD3.TutteBerge`.
- **Declarations:** Exact code in §1.1 (`c6free_strongClique_le_d7`, `c6free_strongClique_le_maxDegree_d7`, `c6free_strongClique_le_fin_d7` + `#print axioms`).

#### Module 19: `LD7/Sanity.lean` (`~350` LOC, Est. `≤ 210 MB`)
- **Imports:** `LD7.Main`, `LD7.CaseU2_K4K4`.
- **Declarations & Proof Strategies:** Exact statements S1–S5 in §1.2 + `#print axioms`.
  - `hairyK5Delta_d7` (`5 ≤ Δ`) follows `LD8/Sanity.lean:14–219` with computable `DecidableRel` ONLY on `hairyK5Delta_d7` (zero instance diamond).
  - `k4dotK4Witness7 : SimpleGraph (Fin 7)` (`Adj u v := (u ≠ v) ∧ ((u = 0 ∨ v = 0) ∨ (1 ≤ u.1 ∧ u.1 ≤ 3 ∧ 1 ≤ v.1 ∧ v.1 ≤ 3) ∨ (4 ≤ u.1 ∧ 4 ≤ v.1))`) has **ZERO `DecidableRel` instance declared**: inside `section ClassicalSanity; open scoped Classical`, `IsC6Free` is proved structurally in ~15 lines (any simple 6-cycle on `Fin 7` visits at most one `K₄` block without crossing `0` twice, impossible since `0` is a cut-vertex separating `{1,2,3}` and `{4,5,6}`!), `IsExtR3Free` in ~25 lines (any 5-set misses at least 2 vertices; if it misses `0` it has `≤ 6` edges; if it includes `0` it hits `{1,2,3}` and `{4,5,6}` in sizes `(3,1)` or `(2,2)`, yielding `K₄ + pend` (`7` edges) or `6` edges, neither containing `F₁` or `F₂`!), `edgeFinset.card = 12` by explicit `Finset` bijection/enumeration of the 12 edges, `IsK4DotK4` directly from `LD7.c6free_extR3_le7_ge12_is_K4dotK4`, and `∀ v, k4dotK4Witness7.degree v ≤ 7` in one line via `Nat.le_of_lt (k4dotK4Witness7.degree_lt_card_verts v)` (`Finite.lean:351`)!

---

## 4. `rg`-Confirmed Declaration Inventory, Replay Script Spec, and Verification Gates

### 4.1 `rg`-Confirmed Mathlib Declarations (Pinned Mathlib `0df444a3`)

Every Mathlib declaration referenced in `PLAN_1D.md` has been directly `rg`-confirmed under `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib`:

| Declaration | Confirmed `file:line` |
|---|---|
| `Finset.card_le_card`, `card_eq_zero`, `card_pos`, `card_erase_of_mem`, `eq_of_subset_of_card_le`, `card_bij` | `Data/Finset/Card.lean:66, 76, 78, 152, 282, 353` |
| `Finset.card_union`, `card_inter`, `card_union_of_disjoint`, `card_sdiff`, `card_sdiff_add_card_eq_card` | `Data/Finset/Card.lean:572, 574, 581, 589, 592` |
| `Finset.exists_subset_card_eq`, `card_eq_one`, `one_lt_card`, `card_eq_succ`, `card_eq_two`, `card_eq_three`, `card_eq_four`, `two_lt_card` *(NB: `card_eq_five` does NOT exist!)* | `Data/Finset/Card.lean:664, 680, 734, 776, 783, 789, 795, 814` |
| `Finset.exists_max_image`, `Finset.exists_min_image` | `Data/Finset/Max.lean:528, 534` |
| `Finset.sum_insert`, `sum_congr`, `sum_filter_add_sum_filter_not`, `sum_erase_add` (`@[to_additive]` of `prod_*`), `Finset.card_biUnion` | `Algebra/BigOperators/Group/Finset/Basic.lean:49, 104, 144, 747, 973` |
| `Finset.sum_le_sum`, `Finset.sum_le_card_nsmul` | `Algebra/Order/BigOperators/Group/Finset.lean:108, 242` |
| `Nat.card_eq_fintype_card`, `Nat.card_coe_set_eq` | `SetTheory/Cardinal/Finite.lean:45`; `Data/Set/Card.lean:628` |
| `SimpleGraph.mem_edgeSet`, `mem_edgeFinset`, `card_edgeFinset_le_card_choose_two`, `mem_neighborFinset`, `card_neighborFinset_eq_degree`, `degree_lt_card_verts`, `degree_le_maxDegree` | `Combinatorics/SimpleGraph/Basic.lean:477`; `Finite.lean:68, 144, 179, 244, 351, 483` |
| `SimpleGraph.sum_degrees_eq_twice_card_edges`, `SimpleGraph.induce`, `SimpleGraph.lineGraph`, `SimpleGraph.edist` | `DegreeSum.lean:102`; `Maps.lean:226`; `LineGraph.lean:34`; `Metric.lean:55` |
| `SimpleGraph.ConnectedComponent`, `connectedComponentMk_eq_of_adj`, `supp`, `eq_of_common_vertex`, `maximal_connected_induce_supp` | `Connectivity/Connected.lean:390, 433, 548, 602, 691` |

### 4.2 `rg`-Confirmed Upstream `CCKP43` / `LD3` / `LD10` / `LD8` Declarations

| Package / File | Confirmed Declarations & Line Numbers |
|---|---|
| `CCKP43/Defs.lean` | `IsStrongCliqueSet` (`:30`), `strongAdj_iff_lineGraph_edist_le_two` (`:79`), `isCycle_exists_two_adj` (`:511`) |
| `LD3/Defs.lean` | `IsC6Free` (`:22`), `isC6Free_of_le` (`:25`), `isC6Free_of_embedding` (`:30`), `edgeInducedGraph` (`:36`), `edgeInducedGraph_le` (`:42`), `edgeInducedGraph_edgeFinset` (`:47`), `edgeInducedGraph_degree_le` (`:57`), `matchingNumber_le_five` (`:146`) |
| `LD3/TutteBergeEasy.lean` & `TutteBerge.lean` | `delGraph_card_verts` (`:46`), `card_edgeFinset_delGraph_eq_sum_components` (`:213`), `delGraph_edges_zero_of_compHalfSum_zero` (`:279`); `tutte_berge_exists` (`:265`) |
| `LD3/CommonC6.lean` | `K33_contains_C6` (`:17`), `P3_weak_C6` (`:46`), `step5_bipartite_C6_common_nbrs` (`:124`), `card_inter_tri_bound` (`:248`), `card_edgeFinset_add_induce_eq` (`:262`), `card_edgeFinset_le_sum_deg_add_del` (`:429`) |
| `LD3/CaseU4.lean` | `k3_u4_accounting` (`:124`), `u4_triple_inter_bound` (`:271`) |
| `LD3/CaseU5_Accounting.lean` | `step4_u5_accounting` (`:57`), `case_U5_compl_maxdeg_le_one` (`:208`, `6 ≤ Δ`), `u5_p3weak_trigger` (`:415`, `7 ≤ Δ`) |
| `LD10/CaseU5_SumBound.lean` | `exists_two_min_image` (`:17`), `nonEdgeCount_comm` (`:34`), `nonEdgeCount_union_left` (`:51`), `nonEdgeCount_union_right` (`:57`), `nonEdgeCount_self_le` (`:63`) |
| `LD10/CaseU4_K3.lean` | `exists_unique_comp_k3_or_le_two` (`:263`), `u4_k3_claimA_nonempty_C0_nbr` (`:381`), `u4_k3_claimB_unique_C0_nbr` (`:465`), `u4_k3_claimC_Uge2_clique` (`:560`), `u4_k3_claimD_pair_distinct_C0_nbrs` (`:647`), `u4_k3_claimD_card_le_two_and_other_le_two` (`:725`), `case_U_eq_4_k3_killer` (`:812`, `7 ≤ Δ`) |
| `LD8/CommonP3u.lean` | `false_of_six_cycle_nodup` (`:14`), `false_of_six_cycle_ld8` (`:29`), `P3_plus_u_C6` (`:47`), `p3_plus_u_trigger` (`:89`) |
| `LD8/P5FreeConn.lean` & `P5Free.lean` | `IsP4Free` (`:19`), `IsP5Free` (`:24`), `conn_p4free_edges_le_pred` (`:89`), `conn_p5free_edges_le_card` (`:196`); `c6free_neighbor_p5free` (`:164`) |
| `LD8/CaseU_Le2_Tools.lean` & `CaseU_Le2_D8.lean` | `c6free_bipartite_NR_bound` (`:18`), `c6free_R_card_one_p3free` (`:156`), `card_edgeFinset_decomp_at_vertex` (`:256`); `c6free_card_edges_le_h8` (`:27`), `case_U_le_2_d8` (`:286`) |
| `LD8/CaseU5_SumExact.lean`, `CaseU5_N43.lean`, `CaseU5_N2.lean` | `nonEdgeCount_eq_zero_iff` (`:15`), `nonEdgeCount_pair` (`:30`), `u5_compl_nbr_sum_bound_exact` (`:76`), `u5_min_ex_le_one_of_B_ge_two` (`:168`), `u5_case_B_card_one_p3u` (`:235`, `≤ 4, ≤ 5`); `two_le_nonEdgeCount_of_nonAdj` (`:35`); `u5_degIn_le_of_nonAdj_pair` (`:13`), `u5_degIn_le1_of_nonAdj_triple` (`:27`), `u5_degIn_le3_of_nonAdj` (`:45`), `u5_N2_extract_AB` (`:69`) |
| `LD8/ExtR3.lean` & `FiveVertGe7.lean` | `HasP5In` (`:20`), `hasP5In_no_common_ext_nbr` (`:52`), `extR3_vertex_cover_criterion` (`:117`), `ContainsF1` (`:164`), `ContainsF2` (`:171`), `extR3_F1_props` (`:202`), `extR3_F2_props` (`:307`); `IsK4Pendant` (`:17`), `IsK2Join3K1` (`:26`), `classify_five_vert_ge7_edges` (`:336`) |
| `LD8/CaseU3_D8.lean`, `CaseU4_Cases_D8.lean`, `CaseU4_D8.lean` | `case_U_eq_3_d8` (`:377`); `sum_deg_inter_eq_twice_card_induce_ld8` (`:259`), `card_nbr_quad_ld8` (`:277`), `sum_quad_eq_ld8` (`:297`), `quad_edge_formula_ld8` (`:306`), `exists_p3_of_card_le_three_edges_ge_two_ld8` (`:333`); `case_U_eq_4_d8` (`:15`) |

### 4.3 Clean Sequential Replay Script Spec (`STRC6/ld7/replay.sh`)

Mirroring verified `STRC6/ld8/replay.sh` (`L1–81`):
- Pre- and post-replay `sha256sum -c --quiet HASHES.sha256` on read-only upstream `cckp43`, `ld3`, `ld10`, `ld8`, plus `PROOF_1D_D7.md.sha256`, `PLAN_1D.md.sha256`, `CRITIQUE_1D.md.sha256`, and `ld7/HASHES.sha256`.
- Requires empty `OUT="${OUT:-/tmp/ld7}"` before build, verifies upstream `.olean` directories `/tmp/{cckp43,ld3,ld10,ld8}`, sets `LEAN_PATH="${MLP}:/tmp/cckp43:/tmp/ld3:/tmp/ld10:/tmp/ld8:${OUT}"`.
- Compiles the `19` modules in exact §2.4 topological order via `"$RUN" "$NEED" "$LEAN" -j1 -M 3000 -s 65536 -R "$HERE/src" -o "$OUT/LD7/${mod}.olean" "$HERE/src/LD7/${mod}.lean"`.
- Asserts `0` `.olean` files inside `STRC6/ld7` and exactly `19` `.olean` files in `$OUT/LD7`.

### 4.4 Mandatory Verification Gates (For `LD7BUILD` & `LD7VERIFY`)

1. **Gate 1 (Cold Isolated Rebuild & `.olean` Bit-Identity):** Copy `.lean` sources only from `CCKP43` (7), `LD3` (10), `LD10` (6), `LD8` (20), and `LD7` (19) into `/tmp/ld7v`, rebuild all `62` modules from scratch, and verify `19/19` bit-for-bit SHA-256 match against `OLEAN_HASHES_build.sha256`.
2. **Gate 2 (Axiom Purity):** `#print axioms` on all 3 headline theorems, all 5 sanity/sharpness theorems, and all exported barrier theorems must depend strictly on `[propext, Classical.choice, Quot.sound]`.
3. **Gate 3 (Static Hygiene Grep — Including Comments/Docstrings):** Zero hits across `STRC6/ld7/src/LD7/*.lean` for `\b(sorry|admit|native_decide|axiom|implemented_by|extern|opaque|unsafe|partial|set_option|interval_cases|ofReduceBool|trustCompiler)\b|local instance|attribute \[instance\]|^import Mathlib$|Mathlib\.Tactic|#eval|#reduce`; `#print` strictly confined to `#print axioms` in `Main.lean` and `Sanity.lean`; `instance` strictly confined to computable `DecidableRel (hairyK5Delta_d7 Δ).Adj` in `Sanity.lean` (zero `DecidableRel` instance on `k4dotK4Witness7`!).
4. **Gate 4 (Module LOC & Memory Ceiling):** Every `.lean` module `≤ 420` LOC (warning threshold `400` LOC) and peak module RSS `≤ 250 MB` (`run_low_lean_candidate_v3.sh 600`); zero `.olean` files inside `/workspace`.
5. **Gate 5 (Adversarial Tamper Suite):** Replacing `7 ≤ Δ` with `6 ≤ Δ` in `CaseU5_D7`, `CaseU01_D7`, `CaseU2_D7`, `CaseU3_D7`, `CaseU4_D7`, and `Main` must fail compilation on every tight $\Delta = 7$ branch (`|U| = 5` `2K2`/`P3W₇`, `|U| ∈ {0, 1}` `h7`, `|U| = 2` `K₄·K₄`, `|U| = 3` `C₅`/`|E| ≤ 4`, `|U| = 4` `K₃`/`K₂`/`P₃`).

---

## 5. Risk Register and Concrete Mitigations

| ID | Risk Description | Severity | Likelihood | Concrete Mitigation (Built Into Plan) |
|---|---|---|---|---|
| **R1** | Individual module exceeds `420` LOC or `250 MB` peak RSS (most plausible candidates: `ExtR3_Nbhd` `~370` LOC, `CaseU01_D7` `~370` LOC, `CaseU2_K4K4` `~360` LOC, `CaseU4_P3_Rules` `~360` LOC, `CaseU4_K2_D7` `~350` LOC). | Medium | Low–Med | Every module already has a `≥ 50`-LOC and `≥ 15`-MB safety margin. Pre-authorized 1-step splits if any module approaches `390` LOC or `235 MB` during `LD7BUILD`: (i) split `CaseU01_D7` into `CaseU1_D7` (`t = 4`) + `CaseU0_D7` (`t = 5` + dispatcher); (ii) split `classify_four_vert_le4` out of `CaseU4_P3_Rules` into `CaseU4_Classify.lean` (`~140` LOC); (iii) split `CaseU2_K4K4` into `CaseU2_D45` + `CaseU2_K4K4`. |
| **R2** | `DecidableRel` / `DecidableEq` instance diamond (`LD10/CRITIQUE_1B.md` `MAJOR-1`) in `Main.lean` or `Sanity.lean` (`k4dotK4_nonvacuity_d7`). | High (if missed) | Very Low | Replicate verified `LD8/Main.lean:59–62` (`convert (G.degree_le_maxDegree v).trans hmax; rfl`) outside `open scoped Classical`; declare computable `DecidableRel` **ONLY** on `hairyK5Delta_d7`, declare **ZERO** `DecidableRel` instance on `k4dotK4Witness7`, and prove `∀ v, k4dotK4Witness7.degree v ≤ 7` directly via `Nat.le_of_lt (k4dotK4Witness7.degree_lt_card_verts v)` inside `section ClassicalSanity`. |
| **R3** | `CaseU4_P3_*` elaboration overhead or heartbeat spikes when repeatedly unfolding `G.neighborFinset x ∩ {p, q, r}` and `c_q`. | Medium | Low–Med | In `CaseU4_P3_Rules`, prove once the exact 3-bit cardinality lemma `card_nbr_p3 : (G.neighborFinset x ∩ C₀).card = (if G.Adj x p then 1 else 0) + (if G.Adj x q then 1 else 0) + (if G.Adj x r then 1 else 0)` and `c_q` sum over `{v₀, v₁, v₂, v₃}`. Then every rule application and `p3_no_cross_edge_dichotomy` works on raw `G.Adj x p/q/r` + `omega` with zero `Finset` unfolding! *(Emergency fallback: if `CaseU4_P3_*` ever hit unexpected build friction, Modules 1–12 + 18–19 remain 100% untouched and ONLY Modules 13–16 would swap to Route (b-min)'s 9 tiny Fixed-$W$ SAT leaves; not expected to be needed.)* |
| **R4** | `LD10.CaseU4_K3` (`2.4 MB` `.olean`) or `LD8.CaseU4_D8` (`4.5 MB` transitive `.olean`) inflating RSS when imported into a medium-sized module. | Medium | Low | Strictly isolated per §2.2: `LD10.CaseU4_K3` is imported ONLY by `CaseU2_D7` (`~220` LOC), `CaseU3_K3_D7` (`~190` LOC), and `CaseU4_D7` (`~140` LOC); `LD8.CaseU4_D8` ONLY by `CaseU4_D7` (`~140` LOC). Calibrated against verified `LD10.CaseU4_D10` (`273` LOC importing `LD10.CaseU4_K3` peaked at only `180 MB`, `ld10/BUILD_REPORT.md:17`). |
| **R5** | Accidental citation of non-existent Mathlib lemmas (cf. `LD8` `CRITIQUE_1C` `MAJOR-2` `Finset.card_eq_five`) or banned tokens in comments/docstrings (`LD10` `MINOR-2`). | Medium | Very Low | Every Mathlib and `LD*` declaration in §3–4 is `rg`-confirmed with exact `file:line`; `5`-element sets are extracted exclusively via `Finset.card_eq_succ` + `Finset.card_eq_four` or iterated `Finset.card_pos` + `Finset.card_erase_of_mem`; Gate 3 greps comments and docstrings too. |
| **R6** | Kernel `decide` timeout on `Fin 7` in `Sanity.lean` (`k4dotK4_nonvacuity_d7`: $7^6$ / $7^5$ tuples are too large for `decide`!). | Medium | Low | Zero `decide` over `Fin 7^5` or `Fin 7^6`: prove `IsC6Free k4dotK4Witness7` structurally (~15 lines via cut-vertex `0` separating `{1,2,3}` and `{4,5,6}`), `IsExtR3Free k4dotK4Witness7` structurally (~25 lines splitting `0 ∈ C₀` vs `0 ∉ C₀`), and `edgeFinset.card = 12` via explicit 12-element `Finset` equality (`ext e; induction e using Sym2.ind`). |

Status: READY
