# Lean 4 Formalization Plan: Target Theorem 1C (Merged Tier 2+3 Pushdown: $k = 3$, $C_6$-Free Graphs, $\Delta \ge 8$)

- **Date:** 2026-11-29 (PST)
- **Role:** Fresh independent planning session (`LD8PLAN`; strictly read-only outside `STRC6/ld8/` and `/tmp/ld8plan/`, zero Lean builds).
- **Target Theorem (Theorem 1C):** Every finite simple $C_6$-free graph $G = (V, E)$ with maximum degree $\Delta(G) \le \Delta$ and $\Delta \ge 8$ satisfies $\omega'_2(G) \le 5(\Delta - 2) = 5\Delta - 10$ (sharp at every $\Delta \ge 8$, including $\Delta = 8$ and $\Delta = 9$, via hairy $K_5$).
- **Companion Human Proof:** [PROOF_1C_D8.md](file:///workspace/research/STRC6/ld8/PROOF_1C_D8.md) (`Status: READY`). Every module and declaration below maps 1-to-1 to Lemmas `C1`–`C17` and Theorems `C6, C11, C15, C18`, and Theorem 1C of `PROOF_1C_D8.md` (incorporating both `PDREV.md` fixes and zero-enumeration algebraic proofs for `P8-C` and `P8-D`).
- **Hard Immutability Constraint (Zero Edits to Verified Upstream Packages):**
  - **`STRC6/cckp43/src/CCKP43/*.lean` (PR #188):** strictly **READ-ONLY** (`8/8` hashes verified).
  - **`STRC6/ld3/src/LD3/*.lean` (PR #204):** strictly **READ-ONLY** (`10/10` hashes verified).
  - **`STRC6/ld10/src/LD10/*.lean` (`VERIFY_1B.md`: `PASS`):** strictly **READ-ONLY** (`6/6` hashes verified).
  - All new and minimally forked Lean code lives strictly in the new package **`LD8`** at `/workspace/research/STRC6/ld8/src/LD8/*.lean`, compiling `.olean`s strictly under `/tmp/ld8/LD8/` with `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/cckp43:/tmp/ld3:/tmp/ld10:/tmp/ld8"`. Zero `.olean` files inside `STRC6/ld8/`.
- **Pinned Mathlib & Toolchain Verified Against:** `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib` (commit `0df444a3`, Lean `v4.33.1`), invoked via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` (`lean -j1 -M 3000 -s 65536`).
- **Memory, Hygiene, and Anti-Diamond Discipline:**
  - Every module is budgeted at **`~95–460` LOC** and **`≤ ~255 MB` peak anon+shmem** (well under the `<= ~300 MB` target, calibrated directly from `LD3/BUILD_REPORT.md` [`140–257 MB`] and `LD10/BUILD_REPORT.md` [`139–246 MB`]).
  - **Zero** `decide` over large finite types (only trivial scalar/tiny constant arithmetic like `Nat.choose 5 2 = 10` or `Fin 5`/`Fin 7` inequalities), **zero** `native_decide`, **zero** `interval_cases` anywhere (not even on small ranges — use `rcases (by omega : ...) with ...`), **zero** `import Mathlib` or `import Mathlib.Tactic.*`, **zero** `sorry`/`admit`/`axiom`/`set_option`/`local instance`/`#eval`.
  - **Zero `DecidableRel` / `DecidableEq` instance diamonds (`LD10/CRITIQUE_1B.md` `MAJOR-1`):** `LD8/Main.lean` isolates `open scoped Classical` behind a `Nat.card (G.neighborSet v)` bridge verbatim from `LD10/Main.lean`; `LD8/Sanity.lean` NEVER declares a default-priority `DecidableRel` instance on any witness graph passed to a `Classical`-elaborated internal lemma, and proves concrete `Finset` equalities via `ext x; simp [...]`, never `rfl`.

---

## 1. Exact Lean 4 Statements of Headline Theorems (`LD8/Main.lean`) and Sharpness Theorems (`LD8/Sanity.lean`)

### 1.1 Pure-Mathlib Headline Theorems (`STRC6/ld8/src/LD8/Main.lean`)

Matching the verified `LD10/Main.lean` style verbatim (`10 ≤ Δ` lowered to `8 ≤ Δ`, `5 * Δ - 10` preserved with zero `Nat`-subtraction truncation since `8 ≤ Δ → 5 * Δ ≥ 40 ≥ 10`), every head symbol and implicit instance in the three public signatures is 100% pure Lean/Mathlib (`SimpleGraph`, `Fintype`, `DecidableRel`, `maxDegree`, `Walk.IsCycle`, `Walk.length`, `edgeSet`, `lineGraph.edist`, `Finset`, `Sym2`):

```lean
import LD3.TutteBerge
import LD8.CaseU_Le2_D8
import LD8.CaseU3_D8
import LD8.CaseU4_D8
import LD8.CaseU5_D8

namespace LD8

open SimpleGraph

section ClassicalAssembly

open scoped Classical
open CCKP43 LD3

private theorem c6free_strongClique_le_d8_classical {V : Type*} [Fintype V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 8 ≤ Δ) (hdeg : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 := by
  have hdeg' : ∀ v : V, G.degree v ≤ Δ := fun v => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact hdeg v
  have hS : IsStrongCliqueSet G C := by
    refine ⟨hC_edges, fun e₁ he₁ e₂ he₂ => ?_⟩
    exact (strongAdj_iff_lineGraph_edist_le_two G
      ⟨e₁, hC_edges e₁ he₁⟩ ⟨e₂, hC_edges e₂ he₂⟩).mpr
      (hC_strong e₁ he₁ e₂ he₂ (hC_edges e₁ he₁) (hC_edges e₂ he₂))
  set H := edgeInducedGraph G C hS.1
  have hμ : matchingNumber H ≤ 5 := matchingNumber_le_five G hC6 C hS
  obtain ⟨U, hTB, _⟩ := tutte_berge_exists H
  have hTB5 : U.card + compHalfSum H U ≤ 5 := by omega
  by_cases h2 : U.card ≤ 2
  · exact case_U_le_2_d8 hΔ hdeg' hC6 hS h2 (by change U.card + compHalfSum H U ≤ 5; omega)
  · rcases (by omega : U.card = 3 ∨ U.card = 4 ∨ U.card = 5) with h3 | h4 | h5
    · exact case_U_eq_3_d8 hΔ hdeg' hC6 hS h3 (by change compHalfSum H U ≤ 2; omega)
    · exact case_U_eq_4_d8 hΔ hdeg' hC6 hS h4 (by change compHalfSum H U ≤ 1; omega)
    · exact case_U_eq_5_d8 hΔ hdeg' hC6 hS h5 (by change compHalfSum H U = 0; omega)

end ClassicalAssembly

/-- **Target Theorem 1C (General Finite Vertex Type `V`, Pure Mathlib Statement):**
    Every finite simple `C₆`-free graph `G` with `G.maxDegree ≤ Δ` and `8 ≤ Δ`
    has every strong clique `C` (`lineGraph.edist ≤ 2`) of cardinality at most `5 * Δ - 10`. -/
theorem c6free_strongClique_le_d8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 8 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 := by
  have hdeg_nat : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ := fun v => by
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    exact (G.degree_le_maxDegree v).trans hdeg
  exact c6free_strongClique_le_d8_classical G hΔ hdeg_nat hC6 C hC_edges hC_strong

/-- **Direct `maxDegree` Corollary:**
    For any finite simple `C₆`-free graph `G` with `8 ≤ G.maxDegree`,
    every strong clique `C` has `C.card ≤ 5 * G.maxDegree - 10`. -/
theorem c6free_strongClique_le_maxDegree_d8 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 8 ≤ G.maxDegree)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * G.maxDegree - 10 :=
  c6free_strongClique_le_d8 G hΔ le_rfl hC6 C hC_edges hC_strong

/-- **`SimpleGraph (Fin N)` Specialization (matching `LD10.c6free_strongClique_le_fin_d10`):** -/
theorem c6free_strongClique_le_fin_d8 {N Δ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hΔ : 8 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 :=
  c6free_strongClique_le_d8 G hΔ hdeg hC6 C hC_edges hC_strong

end LD8
```

### 1.2 Sharpness & Anti-Vacuity Statements (`STRC6/ld8/src/LD8/Sanity.lean`)

Forked cleanly from verified `LD10/Sanity.lean` (zero `LD10.Main` import; computable `instDecidableRelHairyK5DeltaAdj` strictly on `hairyK5Delta` outside `open scoped Classical`; **zero** `DecidableRel` instance on any witness passed to a `Classical` internal lemma, applying `LD10/CRITIQUE_1B.md` `MAJOR-1` & `MINOR-4`):

```lean
/-- **S1 (`hairyK5Delta_sharp`):** Sharpness for EVERY `Δ ≥ 8` (`Fin (5 * (Δ - 3))`). -/
theorem hairyK5Delta_sharp (Δ : ℕ) (hΔ : 8 ≤ Δ) :
    (hairyK5Delta Δ).maxDegree = Δ ∧
    (¬ ∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta Δ).Walk u u), p.IsCycle ∧ p.length = 6) ∧
    (∀ e ∈ hairyK5DeltaEdges Δ, e ∈ (hairyK5Delta Δ).edgeSet) ∧
    (∀ (e₁ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₁ ∈ hairyK5DeltaEdges Δ)
       (e₂ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₂ ∈ hairyK5DeltaEdges Δ)
       (he₁ : e₁ ∈ (hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta Δ).edgeSet),
       (hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (hairyK5DeltaEdges Δ).card = 5 * Δ - 10 ∧
    (hairyK5DeltaEdges Δ).card ≤ 5 * (hairyK5Delta Δ).maxDegree - 10

/-- **S2a (`hairyK5Delta8_concrete`):** Concrete `Δ = 8` (`Fin 25`, `maxDegree = 8`, `|C| = 30`). -/
theorem hairyK5Delta8_concrete :
    (hairyK5Delta 8).maxDegree = 8 ∧
    (hairyK5DeltaEdges 8).card = 30 ∧
    (hairyK5DeltaEdges 8).card ≤ 5 * (hairyK5Delta 8).maxDegree - 10

/-- **S2b (`hairyK5Delta9_concrete`):** Concrete `Δ = 9` (`Fin 30`, `maxDegree = 9`, `|C| = 35`). -/
theorem hairyK5Delta9_concrete :
    (hairyK5Delta 9).maxDegree = 9 ∧
    (hairyK5DeltaEdges 9).card = 35 ∧
    (hairyK5DeltaEdges 9).card ≤ 5 * (hairyK5Delta 9).maxDegree - 10

/-- **S3 (`empty_graph_nonvacuity_d8`):** `Fin 0` check at `Δ = 8` (`|∅| ≤ 30`). -/
theorem empty_graph_nonvacuity_d8 :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 8 ∧
    (∅ : Finset (Sym2 (Fin 0))).card ≤ 5 * 8 - 10

/-- **S4 (`extR3_F1_nonvacuity`):** Instantiates `LD8.extR3_vertex_cover_criterion` + `LD8.extR3_F1_props`
    on the concrete 5-vertex graph `F₁` (`Fin 5`, NO `DecidableRel` instance declared — `MAJOR-1` clean),
    confirming non-vacuity of `ExtR3.lean` and verifying `F₁` is `C₆`-free, strong-clique, and covers `H`. -/
theorem extR3_F1_nonvacuity :
    IsC6Free f1Witness ∧ IsStrongCliqueSet f1Witness f1WitnessEdges ∧
    ∀ u w : Fin 5, (edgeInducedGraph f1Witness f1WitnessEdges ...).Adj u w →
      u ∈ (Finset.univ : Finset (Fin 5)) ∨ w ∈ (Finset.univ : Finset (Fin 5))
```

*(Note: For S4, a 6-vertex witness `f1Witness6 : SimpleGraph (Fin 6)` with `F₁` on `{0, 1, 2, 3, 4}` and isolated vertex `5` exercises non-trivial `C₀ = {0,1,2,3,4} ≠ univ`, verifying `(delGraph H C₀).edgeFinset.card = 0` via `extR3_vertex_cover_criterion` with `hC₀` proved by `ext x; simp [C₀]` — zero `MAJOR-1` diamond!)*

---

## 2. Package Architecture, Upstream Reuse vs. Minimal Forks, Module DAG, and Memory Budget

### 2.1 Unchanged Verified `LD3` and `LD10` Modules Reused Directly (Read-Only)

`LD8` makes **zero edits** to `CCKP43`, `LD3`, or `LD10` and imports only the exact upstream modules it needs (skipping `LD3.KST`, `LD3.CaseU5_Algebra`, `LD3.Main`, `LD3.Sanity`, `LD10.CaseU4_D10`, `LD10.CaseU5_Algebra_D10`, `LD10.Main`, and `LD10.Sanity` from the import graph to keep compile-time memory minimal!):

| Unchanged Upstream Module (Read-Only) | Verified Measured LOC / Peak Mem | Declarations Reused Directly by `LD8` |
|---|---:|---|
| `CCKP43.Defs` (transitive via `LD3.Defs`) | — | `IsStrongCliqueSet`, `strongAdj_iff_lineGraph_edist_le_two`, `list_to_isCycle`, `isCycle_exists_two_adj` |
| `LD3.Defs` | 162 / 141 MB | `IsC6Free`, `edgeInducedGraph`, `edgeInducedGraph_le`, `edgeInducedGraph_edgeFinset`, `edgeInducedGraph_degree_le`, `matchingNumber_le_five` |
| `LD3.TutteBergeEasy` | 301 / 154 MB | `delGraph`, `compHalfSum`, `card_edgeFinset_delGraph_eq_sum_components`, `delGraph_edges_zero_of_compHalfSum_zero` |
| `LD3.TutteBerge` | 361 / 172 MB | `tutte_berge_exists` |
| `LD3.CommonC6` | 434 / 165 MB | `K33_contains_C6`, `P3_weak_C6`, `step5_bipartite_C6_common_nbrs`, `card_inter_tri_bound`, `card_edgeFinset_add_induce_eq`, `card_edgeFinset_le_sum_deg_add_del` |
| `LD3.CaseU4` | 576 / 223 MB | `k3_u4_accounting` (works verbatim even for `C₀ = ∅`!), `u4_triple_inter_bound` (works verbatim for any disjoint `U, I₀` — reused in **both** `CaseU3_D8` and `CaseU4_D8`!) |
| `LD3.CaseU5_Accounting` | 493 / 238 MB | `complDegIn`, `degIn_add_complDegIn`, `step4_u5_accounting`, `case_U5_compl_maxdeg_le_one` (`6 ≤ Δ`), `u5_p3weak_trigger` (`7 ≤ Δ`) |
| `LD10.CaseU4_K3` | 999 / 232 MB | `exists_unique_comp_k3_or_le_two`, `case_U_eq_4_k3_killer` (`7 ≤ Δ` — reused verbatim in `LD8.CaseU4_D8`!) |
| `LD10.CaseU5_SumBound` | 193 / 169 MB | `exists_two_min_image`, `nonEdgeCount`, `nonEdgeCount_comm`, `nonEdgeCount_union_left`, `nonEdgeCount_union_right`, `nonEdgeCount_self_le` |

### 2.2 Fork Policy (`LD8` Only Forks Where Necessary)

Out of the **10** modules in `LD8`, **7 are purely new** (`CommonP3u`, `P5Free`, `CaseU_Le2_D8`, `ExtR3`, `CaseU3_D8`, `CaseU4_D8`, `CaseU5_D8`) and **only 3 are light surgical forks** of verified `LD10` modules:
1. **`LD8/CaseU5_SumExact.lean`**: Light fork of `LD10/CaseU5_SumBound.lean:79–193` (importing `LD10.CaseU5_SumBound` so `nonEdgeCount` and all 5 helpers are reused, NOT duplicated!), retaining `+ 2 * ∑ r ∈ R, ex r` and exact `nonEdgeCount G R R`, plus `u5_case_B_card_one_p3u`.
2. **`LD8/Main.lean`**: Light fork of `LD10/Main.lean` (`96` LOC), lowering `10 ≤ Δ` to `8 ≤ Δ` and dispatching `U.card ≤ 2 / = 3 / = 4 / = 5` to `LD8.*`.
3. **`LD8/Sanity.lean`**: Light fork of `LD10/Sanity.lean` (`395` LOC), lowering `hairyK5Delta_sharp` to `8 ≤ Δ`, adding concrete witnesses for BOTH `Δ = 8` (`Fin 25`, `|C| = 30`) and `Δ = 9` (`Fin 30`, `|C| = 35`), `empty_graph_nonvacuity_d8`, and `extR3_F1_nonvacuity` (clean of `MAJOR-1`).

### 2.3 Module Dependency DAG

```mermaid
flowchart TD
    subgraph UP["Read-Only Verified Upstream (CCKP43 + LD3 + LD10)"]
        L3Defs["LD3.Defs + LD3.TutteBergeEasy"]
        L3TB["LD3.TutteBerge"]
        L3Com["LD3.CommonC6"]
        L3U4["LD3.CaseU4 (k3_u4_accounting, u4_triple_inter_bound)"]
        L3U5Acc["LD3.CaseU5_Accounting (step4, Case7A Δ≥6, p3weak Δ≥7)"]
        L10K3["LD10.CaseU4_K3 (exists_unique_comp_k3, k3_killer Δ≥7)"]
        L10Sum["LD10.CaseU5_SumBound (exists_two_min, nonEdgeCount)"]
    end

    subgraph LD8Pkg["New LD8 Package (STRC6/ld8/src/LD8/) — 10 Small Modules (all <= ~255 MB)"]
        M1["1. LD8.CommonP3u (~175 LOC, <=185 MB)"]
        M2["2. LD8.P5Free (~310 LOC, <=215 MB)"]
        M3["3. LD8.CaseU_Le2_D8 (~390 LOC, <=235 MB)"]
        M4["4. LD8.CaseU5_SumExact (~190 LOC, <=185 MB)"]
        M5["5. LD8.CaseU5_D8 (~420 LOC, <=245 MB)"]
        M6["6. LD8.ExtR3 (~380 LOC, <=230 MB)"]
        M7["7. LD8.CaseU3_D8 (~390 LOC, <=240 MB)"]
        M8["8. LD8.CaseU4_D8 (~430 LOC, <=250 MB)"]
        M9["9. LD8.Main (~98 LOC, <=155 MB)"]
        M10["10. LD8.Sanity (~370 LOC, <=195 MB)"]
    end

    L3Com --> M1
    L3Defs --> M2
    L3Com --> M3
    M2 --> M3
    L10Sum --> M4
    L3U5Acc --> M4
    M1 --> M5
    M4 --> M5
    L3Com --> M6
    L3U4 --> M7
    M6 --> M7
    M5 --> M7
    L3U4 --> M8
    L10K3 --> M8
    L10Sum --> M8
    M1 --> M8
    L3TB --> M9
    M3 --> M9
    M7 --> M9
    M8 --> M9
    M5 --> M9
    M9 --> M10
    M6 --> M10
```

*(Acyclicity check: `CaseU5_D8` has ZERO dependency on `ExtR3` or `CaseU3_D8`; `CaseU3_D8` sits strictly above `CaseU5_D8` and `ExtR3`.)*

### 2.4 Topological Build Order, LOC, and Memory Budget (`<= ~300 MB`, Target `<= ~255 MB`)

| Order | Module (`STRC6/ld8/src/LD8/`) | `PROOF_1C_D8.md` Coverage | Est. LOC | Est. Peak Anon+Shmem | Calibration Reference (`LD3` / `LD10` Measured) |
|---:|---|---|---:|---:|---|
| 1 | `CommonP3u.lean` | §4.1 (Lemma C12 `P3_plus_u_C6` + `p3_plus_u_trigger` + 6-cycle helper) | `150–190` | `165–185 MB` | `LD3.CommonC6` (434 LOC = 165 MB) |
| 2 | `P5Free.lean` | §2.1 (Lemmas C1–C2: connected $P_5$-free, $\mathrm{ex}_{P_5}$, $F[N(v)]$ $P_5$-free) | `280–340` | `190–215 MB` | `LD3.TutteBergeEasy` (301 LOC = 154 MB) |
| 3 | `CaseU_Le2_D8.lean` | §2.2–2.4 (Lemmas C3–C5, Thm. C6: corrected Tool (2), Tool (3), $h''$, $|U| \le 2$) | `350–420` | `205–235 MB` | `LD3.KST` (278 LOC = 176 MB) |
| 4 | `CaseU5_SumExact.lean` | §5.1–5.2 Case 1 (Lemma C16 exact sum bound + $|B| = 1$ `P3U` closure) | `160–200` | `165–185 MB` | `LD10.CaseU5_SumBound` (193 LOC = 169 MB) |
| 5 | `CaseU5_D8.lean` | §5.2 Case 2 & §5.3 (Lemma C17 Case 2 + Thm. C18 `case_U_eq_5_d8_of_del0`) | `380–440` | `220–245 MB` | `LD10.CaseU5_Algebra_D10` (447 LOC = 246 MB) |
| 6 | `ExtR3.lean` | §3.1–3.2 (Lemmas C7–C9: general `ExtR3`, $F_1/F_2$ witnesses, complement split) | `340–410` | `200–230 MB` | `LD10.CaseU4_K3` (999 LOC = 232 MB) |
| 7 | `CaseU3_D8.lean` | §3.3 (Lemma C10 + Thm. C11: $|U| = 3$ accounting + 2 survivors + `ExtR3` dispatch) | `340–410` | `215–240 MB` | `LD10.CaseU4_D10` (273 LOC = 180 MB) + `LD3.CaseU4` (223 MB) |
| 8 | `CaseU4_D8.lean` | §4.2–4.4 (Lemma C14 + Thm. C15: unified $C_0$, $|B| = 1$ `P3U`, $|B| \ge 2$ $B_{\mathrm{ok}}$) | `380–460` | `220–250 MB` | `LD10.CaseU5_Algebra_D10` (447 LOC = 246 MB) |
| 9 | `Main.lean` | §6.1 (Theorem 1C + 2 pure-Mathlib corollaries) | `95–105` | `140–155 MB` | `LD10.Main` (96 LOC = 139 MB) |
| 10 | `Sanity.lean` | §1.2 & §6.2 (sharpness $\Delta \ge 8$, concrete $\Delta = 8, 9$, `Fin 0`, `ExtR3` S4) | `340–400` | `180–195 MB` | `LD10.Sanity` (395 LOC = 188 MB) |
| **Total / Max** | **10 modules** | **All of Theorem 1C ($\Delta \ge 8$)** | **`2,815–3,375`** | **max `≤ ~250 MB`** | **Well under `<= ~300 MB`; est. ~35–45 s total sequential build** |

---

## 3. Per-Module Lemma Specifications & Proof Strategies

**Global coding & hygiene conventions across all 10 modules:**
- Targeted imports **only** (zero `import Mathlib`, zero `import Mathlib.Tactic.*`).
- Zero `interval_cases` anywhere (always `rcases (by omega : ...) with rfl | ...` + `omega`/`decide` on tiny scalar constants).
- Zero `decide` over finite graph/tuple spaces; zero `native_decide`; zero `sorry`/`admit`/`axiom`/`set_option`/`local instance`/`#eval`.
- Keep all Gate-3 banned regex tokens out of comments and docstrings too (`LD10/CRITIQUE_1B.md` `MINOR-2`).
- Internal modules 1–8 use `open scoped Classical` and take `hdeg : ∀ v : V, G.degree v ≤ Δ`; `Main.lean` isolates `Classical` via `Nat.card`; `Sanity.lean` defines computable `DecidableRel` strictly on `hairyK5Delta` outside `Classical` and zero instances on any `Classical` witness.

### 3.1 Modules 1–5 (`CommonP3u`, `P5Free`, `CaseU_Le2_D8`, `CaseU5_SumExact`, `CaseU5_D8`)

#### Module 1: `LD8/CommonP3u.lean` (`~150–190` LOC, Est. `≤ 185 MB`)
- **Imports:** `LD3.CommonC6` (only!).
- **Declarations & Proof Strategies:**
  1. `false_of_six_cycle_ld8`: Given `hC6 : IsC6Free G`, six vertices `v₀ v₁ v₂ v₃ v₄ v₅ : V`, `hnd : [v₀, v₁, v₂, v₃, v₄, v₅].Nodup`, and the 6 adjacencies `G.Adj v₀ v₁, ..., G.Adj v₅ v₀`, returns `False` via `CCKP43.list_to_isCycle`. (Small 15-LOC helper shared across `CommonP3u`, `ExtR3`, `CaseU3_D8`, `CaseU_Le2_D8`.)
  2. `P3_plus_u_C6` (**Lemma C12**):
     - *Signature:* `{V : Type*} [Fintype V] {G : SimpleGraph V} {U I₀ : Finset V} (hdisj : Disjoint U I₀) {u a w b : V} (hu : u ∈ U) (ha : a ∈ U) (hw : w ∈ U) (hb : b ∈ U) (hua : u ≠ a) (huw : u ≠ w) (hub : u ≠ b) (haw : a ≠ w) (hab : a ≠ b) (hwb : w ≠ b) (h_aw : G.Adj a w) (h_wb : G.Adj w b) (h1 : 1 ≤ (G.neighborFinset u ∩ G.neighborFinset a ∩ I₀).card) (h2 : 2 ≤ (G.neighborFinset u ∩ G.neighborFinset b ∩ I₀).card) : ¬ IsC6Free G`.
     - *Strategy:* Extract `x` via `Finset.card_pos.mp`, then `y` from `((G.neighborFinset u ∩ G.neighborFinset b ∩ I₀).erase x)` via `Finset.card_erase_of_mem`/`erase_eq_of_notMem`, and close `(u, x, a, w, b, y)` via `false_of_six_cycle_ld8` (identical structure to `LD3.P3_weak_C6`).
  3. `p3_plus_u_trigger`:
     - *Signature:* Takes `hC6 : IsC6Free G`, `hS : IsStrongCliqueSet G S`, `hdisj : Disjoint U I₀`, `hN : ∀ x ∈ U, Δ ≤ (H.neighborFinset x ∩ I₀).card + g x`, pairwise distinct `u, a, w, b ∈ U`, `G.Adj a w`, `G.Adj w b`, `¬ G.Adj u a`, `¬ G.Adj u b`, and `max (g u) (g a) + 3 ≤ Δ ∧ max (g u) (g b) + 2 ≤ Δ` (or symmetric version), returning `False`.
     - *Strategy:* Apply `LD3.step5_bipartite_C6_common_nbrs` twice (`(u, a)` and `(u, b)`), rewrite `(G.neighborFinset u ∩ I₀) ∩ (G.neighborFinset a ∩ I₀) = G.neighborFinset u ∩ G.neighborFinset a ∩ I₀` by `ext; simp; tauto`, obtain `2 ≤ card` and `1 ≤ card` by `omega`, and invoke `P3_plus_u_C6` (swapping `a, b` so the `≥ 1` side is first).

#### Module 2: `LD8/P5Free.lean` (`~280–340` LOC, Est. `≤ 215 MB`)
- **Imports:** `LD3.Defs`, `LD3.TutteBergeEasy`, `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`, `Mathlib.Combinatorics.SimpleGraph.Paths`, `Mathlib.Data.Finset.Card`.
- **Declarations & Proof Strategies:**
  1. `IsP4Free (K : SimpleGraph W) : Prop` & `IsP5Free (K : SimpleGraph W) : Prop`: Explicit `¬ ∃ u₀ u₁ u₂ u₃, [u₀, u₁, u₂, u₃].Nodup ∧ ...` (and 5-vertex version). Keeps path manipulation 100% elementary without fighting `Walk.IsPath` coercions except once in Case 1c.
  2. `exP5 (d : ℕ) : ℕ := 6 * (d / 4) + (d % 4).choose 2`, `exP5_superadditive (a b : ℕ) : exP5 a + exP5 b ≤ exP5 (a + b)`, `le_exP5_of_ge_five {m : ℕ} (hm : 5 ≤ m) : m ≤ exP5 m`:
     - *Strategy:* Write `a = 4 * (a / 4) + a % 4` (`Nat.div_add_mod`), split `a % 4 ∈ {0, 1, 2, 3}` and `b % 4 ∈ {0, 1, 2, 3}` via `rcases (by omega : ...)` (`16` trivial cases discharged by `omega`/`simp [exP5]`).
  3. `conn_p4free_edges_le_pred`: Connected `IsP4Free K` on `5 ≤ Fintype.card W` has `K.edgeFinset.card ≤ Fintype.card W - 1`.
     - *Strategy:* Extract an edge `u v` via `Preconnected.exists_adj_of_nontrivial` (`Connected.lean:746`), then `w ∉ {u, v}` adjacent to `u` or `v` (using connectivity: if no edge leaves `{u, v}`, `W = {u, v}`, contradicting `5 ≤ card`). Show every edge `x y` hits `u`: in Subcase 1c (`{x, y} ∩ {v, w} = ∅`), extract a simple path `p` from `u` to `x` via `Preconnected.exists_isPath` (`Connected.lean:304`), take the first vertex along `p.support` landing in `{x, y}` (`List.findIdx` / strong induction on walk length), and read off `(w, u, x', y')` if length `1` or `(p_{r-2}, p_{r-1}, x', y')` if length `≥ 2`. Finally inject `K.edgeFinset` into `K.neighborFinset u`, giving `card ≤ K.degree u ≤ card W - 1`.
  4. `conn_p5free_edges_le_card` (**Lemma C1**): Connected `IsP5Free K` on `5 ≤ Fintype.card W` has `K.edgeFinset.card ≤ Fintype.card W`.
     - *Strategy:* Split `by_cases hP4 : IsP4Free K`. If true, apply `conn_p4free_edges_le_pred`. Otherwise unpack a simple `P₄` `(a, b, c, d)`, define `S₀ := {a, b, c, d}`, `Z := Finset.univ \ S₀`, `Z₁ := Z.filter (fun z => K.Adj z b ∨ K.Adj z c)`. Prove no `z ∈ Z` touches `a`, `d`, or both `b, c`, and no `z ∈ Z₁` touches any `z' ∈ Z` (5 one-line `P₅` contradictions). Show `Z = Z₁` by connectivity (any path from `a` to `z ∈ Z \ Z₁` has a first exit from `S₀ ∪ Z₁`, impossible!). Hence `K.edgeFinset` splits into `E(K[S₀])` (`≤ 4`, picking `z₀ ∈ Z` adjacent to `b` or `c` and ruling out `s(a, d)` and `s(a, c)` or `s(b, d)`) plus edges incident to `Z` (in bijection with `Z`, cardinality `card W - 4`).
  5. `p5free_card_edges_le` (**Lemma C2**): Any `IsP5Free G₀` has `G₀.edgeFinset.card ≤ exP5 (Fintype.card W)`.
     - *Strategy:* Decompose `G₀.edgeFinset.card = ∑ c : G₀.ConnectedComponent, (G₀.induce c.supp).edgeFinset.card` (exact analog of `LD3.card_edgeFinset_delGraph_eq_sum_components`), use `(c.maximal_connected_induce_supp).1` (`Connected.lean:691`) for connectivity of each component, bound `card ≤ 4` by `card_edgeFinset_le_card_choose_two` and `5 ≤ card` by Lemma C1 + `le_exP5_of_ge_five`, and sum via `exP5_superadditive`.
  6. `c6free_neighbor_p5free`: For `IsC6Free F` and `v : W`, `IsP5Free (F.induce (F.neighborSet v))`, hence `(F.induce (F.neighborFinset v : Set W)).edgeFinset.card ≤ exP5 (F.degree v)`.

#### Module 3: `LD8/CaseU_Le2_D8.lean` (`~350–420` LOC, Est. `≤ 235 MB`)
- **Imports:** `LD8.P5Free`, `LD8.CommonP3u`, `LD3.CommonC6`, `Mathlib.Data.Finset.Max`.
- **Declarations & Proof Strategies:**
  1. `c6free_bipartite_NR_bound` (**Lemma C3(2)**, Corrected `PDREV` Tool (2)):
     - *Signature:* `{W : Type*} [Fintype W] (F : SimpleGraph W) (hC6 : IsC6Free F) (v : W) : let N := F.neighborFinset v; let R := (Finset.univ.erase v) \ N; let eNR := ∑ u ∈ R, (F.neighborFinset u ∩ N).card; eNR ≤ 2 * R.card ∨ eNR + 4 ≤ N.card + 2 * R.card ∨ eNR + 1 ≤ N.card + R.card`.
     - *Strategy:* Define `R3 := R.filter (fun u => 3 ≤ (F.neighborFinset u ∩ N).card)` and `R2 := R.filter (fun u => (F.neighborFinset u ∩ N).card = 2)`. Prove pairwise disjointness of `A u := F.neighborFinset u ∩ N` for `u ∈ R3` against `u' ∈ R3 ∪ R2` (`false_of_six_cycle_ld8` on `(v, w₁, r₁, w₂, r₂, w₃)`). Use `Finset.card_biUnion` (`Algebra/BigOperators/Group/Finset/Basic.lean:973`) to get `s := ∑ u ∈ R3, (A u).card = (R3.biUnion A).card ≤ N.card`. Split on `R3.card = 0`, `s + 2 ≤ N.card`, and `N.card ≤ s + 1` (showing `R2 = ∅` in the third branch since any `u ∈ R2` has `A u ⊆ N \ (R3.biUnion A)` of size `≤ 1 < 2`)! Zero subtraction, zero double-max!
  2. `c6free_R_card_one_p3free` (**Lemma C4**, Unified Tool (3)):
     - *Signature:* For `IsC6Free F`, `v : W`, `N := F.neighborFinset v`, `5 ≤ N.card`, `r ∉ insert v N`, `N.card - 1 ≤ (F.neighborFinset r ∩ N).card`, proves `2 * (F.induce (N : Set W)).edgeFinset.card ≤ N.card`.
     - *Strategy:* Prove every `w ∈ N` has `((F.induce (N : Set W)).degree ⟨w, hw⟩) ≤ 1` (if `≥ 2`, pick distinct `w₂, w₄ ∈ N` adjacent to `w`, pick endpoint in `A := F.neighborFinset r ∩ N` since `|N \ A| ≤ 1`, pick `w₁ ∈ A \ {w₂, w, w₄}` since `4 ≤ |A|`, close `(v, w₁, r, w₂, w, w₄)` via `false_of_six_cycle_ld8`), then apply `SimpleGraph.sum_degrees_eq_twice_card_edges`.
  3. `card_edgeFinset_decomp_at_vertex`: Exact partition `F.edgeFinset.card = F.degree v + (F.induce (N : Set W)).edgeFinset.card + (∑ u ∈ R, (F.neighborFinset u ∩ N).card) + (F.induce (R : Set W)).edgeFinset.card` (filter `F.edgeFinset` into 4 pairwise disjoint subsets: incident to `v`, inside `N`, crossing `N × R`, inside `R`).
  4. `h8 : ℕ → ℕ` (`0, 3, 10, 14, 22, 30`), `h8_superadditive`, `h8_mono`, `c6free_card_edges_le_h8` (**Lemma C5**):
     - *Strategy:* Pick max-degree vertex `v` (`Finset.exists_max_image Finset.univ F.degree` when `Nonempty W`), get handshake `2 * F.edgeFinset.card ≤ Fintype.card W * d` and `card_edgeFinset_decomp_at_vertex`, then `rcases (by omega : d = ...)` over `d ≤ n₀ - 1` applying Lemmas C2, C3, C4 and `omega`!
  5. `delGraph_edges_le_h8` & `case_U_le_2_d8` (**Theorem C6**): Exact analog of `LD3/KST.lean:204–277` with `h8` and `8 ≤ Δ` for `U.card ≤ 2`.

#### Module 4: `LD8/CaseU5_SumExact.lean` (`~160–200` LOC, Est. `≤ 185 MB`)
- **Imports:** `LD10.CaseU5_SumBound` (transitively brings in `LD3.CaseU5_Accounting`, `Mathlib.Data.Finset.Max`).
- **Declarations & Proof Strategies:**
  1. `u5_compl_nbr_sum_bound_exact` (**Lemma C16**):
     - *Signature:* Identical hypotheses to `LD10.u5_compl_nbr_sum_bound_strong`, conclusion `let N := ...; let R := (U.erase c) \ N; 2 * (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) + 2 * ex c + 2 * (∑ r ∈ R, ex r) + nonEdgeCount G N N + 2 ≤ 8 * N.card + nonEdgeCount G R R`.
     - *Strategy:* Fork `LD10/CaseU5_SumBound.lean:87–192`, dropping `hRR_le` and strengthening `hex_sum` to the exact equality `(∑ x ∈ N, ex x) + ex c + (∑ r ∈ R, ex r) = ∑ x ∈ U, ex x` (from `U = {c} ∪ (N ∪ R)` disjoint union).
  2. `u5_case_B_card_one_p3u` (**Lemma C17 Case 1**, valid even for `7 ≤ Δ`!):
     - *Signature:* Under `U.card = 5`, `2 * mG = ∑ x ∈ U, complDegIn G U x`, `(∑ x ∈ U, ex x) + 1 ≤ mG`, `hB1 : (U.filter fun x => 2 ≤ complDegIn G U x) = {c}`, produces `a, w, b ∈ U` pairwise distinct from `c` and each other with `G.Adj a w`, `G.Adj w b`, `¬ G.Adj c a`, `¬ G.Adj c b`, `max (f c) (f a) ≤ 4`, `max (f c) (f b) ≤ 5`.
     - *Strategy:* Reuse `LD10/CaseU5_Algebra_D10.lean:28–100` (`hN_deg1`, `hsum_dbar`), pick `a, b ∈ N` via `LD10.exists_two_min_image`, pick any `w ∈ U \ {c, a, b}` (card `5 - 3 = 2 > 0`), deduce `G.Adj a w` and `G.Adj b w` immediately from `complDegIn G U a = 1` with unique non-neighbor `c`, and check `N.card ∈ {2, 3, 4}` by `omega`.

#### Module 5: `LD8/CaseU5_D8.lean` (`~380–440` LOC, Est. `≤ 245 MB`)
- **Imports:** `LD8.CommonP3u`, `LD8.CaseU5_SumExact`.
- **Declarations & Proof Strategies:**
  1. `u5_case_B_card_ge_two_d8` (**Lemma C17 Case 2**):
     - *Signature:* Same setup with `2 ≤ B.card`, proves `(∃ c ∈ B, ∃ u ∈ N(c), ∃ v ∈ N(c), u ≠ v ∧ f u ≤ f v ∧ max (f c) (f u) + max (f c) (f v) ≤ d_c + 5) ∨ (∃ u ∈ U, ∃ a ∈ U, ∃ w ∈ U, ∃ b ∈ U, pairwise_distinct ∧ G.Adj a w ∧ G.Adj w b ∧ ¬ G.Adj u a ∧ ¬ G.Adj u b ∧ max (f u) (f a) ≤ 5 ∧ max (f u) (f b) ≤ 6)`.
     - *Strategy:* `by_contra hnot; push Not at hnot` (giving hypotheses `hNoP3W` and `hNoP3U` directly!). Pick `c ∈ B` minimizing `ex` (`Finset.exists_min_image`), deduce `ex c ≤ 1` (`mG ≤ 2 * B.card`, same 40 lines as `LD10/CaseU5_Algebra_D10.lean`), pick `a, b ∈ N` via `LD10.exists_two_min_image`, apply `u5_compl_nbr_sum_bound_exact`, and split `rcases (by omega : N.card = 2 ∨ N.card = 3 ∨ N.card = 4)` following Subcases 2.1, 2.2, 2.3 of `PROOF_1C_D8.md` §5.2 verbatim! Helper private lemma `nonEdgeCount_eq_zero_iff` (`nonEdgeCount G N N = 0 ↔ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → G.Adj x y`) and `nonEdgeCount_pair` (`R = {r₁, r₂} → nonEdgeCount G R R = if G.Adj r₁ r₂ then 0 else 2`) keep Subcases 2.2 and 2.3 crisp and short.
  2. `case_U_eq_5_d8_of_del0` & `case_U_eq_5_d8` (**Theorem C18**):
     - *Signature of `_of_del0`:* Takes `(hΔ : 8 ≤ Δ)`, `hdeg`, `hC6`, `hS`, `(hU : U.card = 5)`, `(hdel0 : (delGraph H U).edgeFinset.card = 0)` $\to$ `S.card ≤ 5 * Δ - 10`.
     - *Strategy:* `LD3.step4_u5_accounting` $\to$ `B = ∅` via `LD3.case_U5_compl_maxdeg_le_one (by omega : 6 ≤ Δ)` $\to$ `B.card = 1` via `u5_case_B_card_one_p3u` + `p3_plus_u_trigger` $\to$ `2 ≤ B.card` via `u5_case_B_card_ge_two_d8` + `LD3.u5_p3weak_trigger (by omega : 7 ≤ Δ)` / `p3_plus_u_trigger`.
     - `case_U_eq_5_d8` is a 2-line wrapper calling `LD3.delGraph_edges_zero_of_compHalfSum_zero` then `case_U_eq_5_d8_of_del0`.

---

### 3.2 Modules 6–10 (`ExtR3`, `CaseU3_D8`, `CaseU4_D8`, `Main`, `Sanity`)

#### Module 6: `LD8/ExtR3.lean` (`~340–410` LOC, Est. `≤ 230 MB`)
- **Imports:** `LD8.CommonP3u`, `LD3.CommonC6`, `Mathlib.Combinatorics.SimpleGraph.Finite`.
- **Declarations & Proof Strategies:**
  1. `HasP4In (H : SimpleGraph V) (C₀ : Finset V) (a b : V) : Prop` & `HasP5In (H : SimpleGraph V) (C₀ : Finset V) (a b : V) : Prop`: Explicit `∃ p₁ ∈ C₀, ∃ p₂ ∈ C₀, [a, p₁, p₂, b].Nodup ∧ H.Adj a p₁ ∧ ...` (and 5-vertex version).
  2. `ExtR3Props (H : SimpleGraph V) (C₀ : Finset V) : Prop`: Conjunction of Lemma C7's three properties:
     - `(1)` `∀ a ∈ C₀, ∀ b ∈ C₀, ∀ c ∈ C₀, a ≠ b → a ≠ c → b ≠ c → H.Adj a b ∨ H.Adj a c ∨ H.Adj b c` ($\alpha \le 2$),
     - `(2)` `∃ x₀ y₀ : V, ∀ a ∈ C₀, ∀ b ∈ C₀, a ≠ b → s(a, b) ≠ s(x₀, y₀) → HasP4In H C₀ a b` ($\le 1$ missing $P_4$-pair),
     - `(3)` `∀ a ∈ C₀, ∀ b ∈ C₀, ∀ c ∈ C₀, a ≠ b → a ≠ c → b ≠ c → HasP5In H C₀ a b ∨ HasP5In H C₀ a c ∨ HasP5In H C₀ b c` (no $P_5$-free triple).
  3. `extR3_vertex_cover_criterion` (**Lemma C7**):
     - *Signature:* `IsC6Free G → IsStrongCliqueSet G S → C₀.card = 5 → ExtR3Props H C₀ → (delGraph H C₀).edgeFinset.card = 0`.
     - *Strategy:* Assume an edge `s(⟨u, hu⟩, ⟨w, hw⟩)` in `delGraph H C₀` (so `u ∉ C₀, w ∉ C₀, H.Adj u w`). Set `Su := G.neighborFinset u ∩ C₀`, `Sw := G.neighborFinset w ∩ C₀`. Prove `Su.card ≤ 2` and `Sw.card ≤ 2` via property `(3)` + `false_of_six_cycle_ld8`; prove `3 ≤ (Su ∪ Sw).card` via property `(1)` + strong-cliquehood on `C₀ \ (Su ∪ Sw)`; extract two distinct unordered cross-pairs `{a, b}` and `{a', b'}` (`a, a' ∈ Su`, `b, b' ∈ Sw`, `a ≠ b`, `a' ≠ b'`, `s(a, b) ≠ s(a', b')`); apply property `(2)` to get `HasP4In` on one of them and close `C₆` via `false_of_six_cycle_ld8`!
  4. `extR3_F1_props` & `extR3_F2_props` (**Lemma C8**):
     - *Signature:* Given pairwise distinct `v₀ v₁ v₂ v₃ v₄ : V` with `C₀ = {v₀, v₁, v₂, v₃, v₄}` and the 7 edge hypotheses of `F₁` (resp. `F₂`) in `H`, proves `ExtR3Props H C₀`.
     - *Strategy:* For `(1)` and `(3)`, membership in `{v₀, v₁, v₂, v₃, v₄}` splits cleanly into explicit triples (at most $\binom{5}{3} = 10$ unordered triples, handled via `rcases` — zero `decide` over graph types!); for `(2)`, choose `x₀ := v₀, y₀ := v₀` for `F₁` (`0` missing pairs!) and `x₀ := v₂, y₀ := v₃` for `F₂` (only `s(v₂, v₃)` excluded!), providing the exact 10 / 9 explicit `P₄` witnesses verified in `/tmp/ld8plan/verify_p8b.py`!
  5. `classify_five_vert_ge7_edges` (**Lemma C9**):
     - *Signature:* Given `C₀.card = 5` and `7 ≤ (H.induce (C₀ : Set V)).edgeFinset.card`, returns a 4-way disjunction: `IsK4Pendant H C₀ ∨ IsK2Join3K1 H C₀ ∨ ContainsF1 H C₀ ∨ ContainsF2 H C₀`.
     - *Strategy:* Work on complement degrees `cd x := (C₀.filter fun y => y ≠ x ∧ ¬ H.Adj x y).card` and complement edge count `mc := 10 - (H.induce C₀).edgeFinset.card ≤ 3` (proved via `∑ x ∈ C₀, cd x = 2 * mc`). Split via `by_cases`: (A) `∃ w₀ ∈ C₀, 3 ≤ cd w₀` $\to$ `IsK4Pendant`; (B) `∃ a₁ a₂ a₃ ∈ C₀, pairwise distinct & pairwise non-adj` $\to$ `IsK2Join3K1`; (C.1) complement has a `P₄` $\to$ `ContainsF1`; (C.2) complement has a `P₃` $\to$ `ContainsF2`; (C.3) complement max degree `≤ 1` (`mc ≤ 2` matching) $\to$ `ContainsF1`! Every step uses elementary `Finset.card_eq_one`/`two`/`three`/`five` extractions.

#### Module 7: `LD8/CaseU3_D8.lean` (`~340–410` LOC, Est. `≤ 240 MB`)
- **Imports:** `LD3.CaseU4` (for `LD3.u4_triple_inter_bound`), `LD8.ExtR3`, `LD8.CaseU5_D8`, `Mathlib.Data.Finset.Max`.
- **Declarations & Proof Strategies:**
  1. `exists_unique_comp_five_of_del_ge7`: Given `compHalfSum H U ≤ 2` and `7 ≤ (delGraph H U).edgeFinset.card`, extracts `C₀ : Finset V` with `Disjoint U C₀`, `C₀.card = 5`, `7 ≤ (H.induce (C₀ : Set V)).edgeFinset.card`, and `(delGraph H U).edgeFinset.card = (H.induce (C₀ : Set V)).edgeFinset.card`.
     - *Strategy:* Reuse `LD3.card_edgeFinset_delGraph_eq_sum_components`. If `∀ c, c.supp.ncard / 2 ≤ 1`, then every component has `≤ 3` edges (since `ncard ≤ 3`), and since `compHalfSum ≤ 2`, at most two components have `ncard / 2 = 1`, giving `∑ edges ≤ 3 + 3 = 6 < 7`, contradiction! Hence `∃ c₀, c₀.supp.ncard / 2 = 2`, forcing all other components to have `ncard / 2 = 0` (`0` edges), so `C₀` is `c₀.supp` lifted to `Finset V` (identically to `LD3/CaseU4.lean:42–120`), and `C₀.card ≤ 4` would give `≤ 6 < 7` edges, forcing `C₀.card = 5`!
  2. `u3_accounting_exact` (**Lemma C10**): Fork `LD3.k3_u4_accounting` (`LD3/CaseU4.lean:124–268`) verbatim with `hU : U.card = 3` (dropping `hC₀_card : C₀.card ≤ 3` and replacing `4 * Δ` by `3 * Δ`, ~115 LOC).
  3. `u3_k2_join_3k1_d8` & `u3_k4_pendant_d8` (**Subcases 2A & 2B at $\Delta = 8$**):
     - *Strategy:* From `u3_accounting_exact` at `Δ = 8`, `|E(H[C₀])| = 7`, and `31 ≤ S.card`, deduce `eGU = 0` and `∑ x ∈ U, ex x = 0`, so `U = {u₁, u₂, u₃}` is independent in `G` and `ex x = 0` for all `x ∈ U`.
     - In `K₂ ∨ 3K₁`: show `c_u ≤ 3` (else 2 hits in `{a₁, a₂, a₃}` close `C₆` via `false_of_six_cycle_ld8`), pick `u₃` maximizing `c_x` (`Finset.exists_max_image`), apply `LD3.u4_triple_inter_bound` + `LD3.K33_contains_C6`.
     - In `K₄ + pendant`: show `w₀ ∈ N_G(u) → c_u ≤ 2` (else `C₆` via `(u, w₀, v₀, v_j, v_k, v_i)`), else `N_G(u) ∩ C₀ ⊆ K₄` (`c_u ≤ 4`). Order `c_{u₁} ≤ c_{u₂} ≤ c_{u₃}`: if `c_{u₃} ≤ 3`, close by `LD3.u4_triple_inter_bound` + `LD3.K33_contains_C6`; if `c_{u₃} = 4` (`N_G(u₃) ∩ C₀ = K₄`), show `N_G(u_i) ∩ K₄ = ∅` for `i ∈ {1, 2}` (using `step5_bipartite_C6_common_nbrs` to get `z ∈ S_{u_i}^0 ∩ S_{u₃}^0` and closing `(u_i, a, q, b, u₃, z)`), giving `c_{u₁}, c_{u₂} ≤ 1`, then close by `step5_bipartite_C6_common_nbrs` + `LD3.card_inter_tri_bound` + `LD3.P3_weak_C6` (noting `S_x^0 ⊆ G.neighborFinset x \ U`)!
  4. `case_U_eq_3_d8` (**Theorem C11**):
     - *Strategy:* If `(delGraph H U).edgeFinset.card ≤ 6`, `card_edgeFinset_le_sum_deg_add_del` + `omega` closes immediately (`3 * Δ + 6 ≤ 5 * Δ - 10`). Else extract `C₀` via `exists_unique_comp_five_of_del_ge7`, dispatch `classify_five_vert_ge7_edges`:
       - `ContainsF1` / `ContainsF2` $\to$ `extR3_F1_props` / `extR3_F2_props` $\to$ `extR3_vertex_cover_criterion` $\to$ `LD8.case_U_eq_5_d8_of_del0`!
       - `IsK4Pendant` / `IsK2Join3K1` $\to$ if `9 ≤ Δ`, `omega` closes `3 * Δ + 7 ≤ 5 * Δ - 10`; if `Δ = 8`, call `u3_k4_pendant_d8` / `u3_k2_join_3k1_d8`!

#### Module 8: `LD8/CaseU4_D8.lean` (`~380–460` LOC, Est. `≤ 250 MB`)
- **Imports:** `LD3.CaseU4`, `LD10.CaseU4_K3`, `LD10.CaseU5_SumBound` (for `exists_two_min_image`), `LD8.CommonP3u`, `Mathlib.Data.Finset.Max`.
- **Declarations & Proof Strategies:**
  1. `u4_algebraic_d8` (**Lemma C14**):
     - *Signature:* `{V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V} (hU : U.card = 4) {cx ex : V → ℕ} (hcx : ∀ x ∈ U, cx x ≤ 3) (hbud : (G.induce (U : Set V)).edgeFinset.card + ∑ x ∈ U, ex x ≤ 3) : (∃ u ∈ U, ∃ a ∈ U, ∃ w ∈ U, ∃ b ∈ U, pairwise_distinct ∧ G.Adj a w ∧ G.Adj w b ∧ ¬ G.Adj u a ∧ ¬ G.Adj u b ∧ max (g u) (g a) ≤ 5 ∧ max (g u) (g b) ≤ 5) ∨ (∃ c ∈ U, ∃ a ∈ U, ∃ b ∈ U, c ≠ a ∧ c ≠ b ∧ a ≠ b ∧ ¬ G.Adj c a ∧ ¬ G.Adj c b ∧ g a ≤ g b ∧ max (g c) (g a) + max (g c) (g b) ≤ d c + cx c + 5 ∧ max (g c) (g a) ≤ 4 ∧ max (g c) (g b) ≤ 5)`.
     - *Strategy:* Exact Lean transcription of `PROOF_1C_D8.md` Lemma C14! Define `B := U.filter (fun x => dx x ≤ 1)`. Handshake `∑ x ∈ U, dx x = 2 * eGU` (reuse the 12-line `hind_deg` proof from `LD3/CaseU4.lean:234`) gives `1 ≤ B.card`.
       - `B.card = 1`: extract `u`, show `eGU = 3, ∑ ex = 0, dx u = 0`, extract `U.erase u = {a, b, w}` (`Finset.card_eq_three`), show `dx a = dx b = dx w = 2` so `G.Adj a w` and `G.Adj w b` $\to$ Left branch!
       - `2 ≤ B.card`: define `Bok := B.filter (fun x => dx x + cx x + 2 * ex x ≤ 5)`. Prove `Bok.Nonempty` in 8 lines (`B \ Bok` has `ex ≥ 1`, `U \ B` has `dx ≥ 2`, so `Bok = ∅ → eGU + ∑ ex ≥ (4 - B.card) + B.card = 4 > 3`). Choose `c ∈ Bok` maximizing `fun x => 4 * (dx x + cx x) + (3 - ex x)` (`Finset.exists_max_image` — pure `ℕ` key encoding lexicographic `(dx + cx, -ex)` with zero `Int`!). Pick `a, b ∈ N` via `LD10.exists_two_min_image`. Prove `M_a + M_b ≤ dx c + cx c + 5` across Orderings (i), (ii) (`dx c = 1` vs `0`), and (iii) (`dx c = 1` vs `0`), then deduce `M_a ≤ 4` and `M_b ≤ 5` by `omega`!
  2. `case_U_eq_4_d8` (**Theorem C15**):
     - *Strategy:* Split `compHalfSum H U = 0 ∨ compHalfSum H U = 1`.
       - If `= 0`: set `C₀ := ∅`, `hdel : (delGraph H U).edgeFinset.card = (H.induce (∅ : Set V)).edgeFinset.card` (both `= 0` by `LD3.delGraph_edges_zero_of_compHalfSum_zero` and `card_edgeFinset_le_card_choose_two`).
       - If `= 1`: invoke `LD10.exists_unique_comp_k3_or_le_two`; on the `K₃` branch immediately call unchanged `LD10.case_U_eq_4_k3_killer (by omega : 7 ≤ Δ)`! On the `eC₀ ≤ 2` branch, fall through to the unified `C₀` closure!
       - Unified `eC₀ ≤ 2` closure: invoke unchanged `LD3.k3_u4_accounting`, deduce `eGU + ∑ ex ≤ 3` by `omega`, call `u4_algebraic_d8`: Left branch closes by `p3_plus_u_trigger`; Right branch closes by `LD3.step5_bipartite_C6_common_nbrs` + `LD3.u4_triple_inter_bound` + `LD3.P3_weak_C6` (using `S_x^0 ⊆ G.neighborFinset x \ U`)!

#### Module 9: `LD8/Main.lean` (`~95–105` LOC, Est. `≤ 155 MB`)
- **Imports:** `LD3.TutteBerge`, `LD8.CaseU_Le2_D8`, `LD8.CaseU3_D8`, `LD8.CaseU4_D8`, `LD8.CaseU5_D8`.
- **Declarations:** Exact code in §1.1 (`c6free_strongClique_le_d8`, `c6free_strongClique_le_maxDegree_d8`, `c6free_strongClique_le_fin_d8`) + `#print axioms` checks.

#### Module 10: `LD8/Sanity.lean` (`~340–400` LOC, Est. `≤ 195 MB`)
- **Imports:** `LD8.Main`, `LD8.ExtR3`, `Mathlib.Combinatorics.SimpleGraph.Finite`.
- **Declarations:**
  - Fork of `LD10/Sanity.lean:20–288` with `hairyK5Delta_sharp` lowered to `(hΔ : 8 ≤ Δ)` (zero changes to `hairyK5Delta_degree_core` which already takes `5 ≤ Δ`!), concrete `hairyK5Delta8_concrete` (`Δ = 8`, `Fin 25`, `maxDegree = 8`, `|C| = 30`) and `hairyK5Delta9_concrete` (`Δ = 9`, `Fin 30`, `maxDegree = 9`, `|C| = 35`), and `empty_graph_nonvacuity_d8` (`Fin 0`, `Δ = 8`).
  - `section ClassicalSanity; open scoped Classical`: `f1Witness6 : SimpleGraph (Fin 6)` (**NO `DecidableRel` instance declared — avoids `MAJOR-1`!**), proving `extR3_F1_nonvacuity` by invoking `LD8.extR3_F1_props` + `LD8.extR3_vertex_cover_criterion` with `hC₀ : C₀ = {0, 1, 2, 3, 4}` proved via `by ext x; simp [C₀]` (never `rfl`), confirming `IsC6Free f1Witness6 ∧ IsStrongCliqueSet f1Witness6 S ∧ (delGraph H C₀).edgeFinset.card = 0`!

---

## 4. Verified API Reference, Replay Script Spec, and Verification Gates

### 4.1 Verified Mathlib Declarations Used Beyond `LD10`

All 23 Mathlib declarations verified in [ld10/CRITIQUE_1B.md §4.1](file:///workspace/research/STRC6/ld10/CRITIQUE_1B.md#L110-L133) are reused directly, plus these 5 newly verified pinned-Mathlib declarations (`/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib/`, commit `0df444a3`, Lean `v4.33.1`):

| Declaration | Verified `Mathlib/...` `file:line` | Role in `LD8` |
|---|---|---|
| `SimpleGraph.Preconnected.exists_isPath` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:304` | Extract simple path from `u` to `x` in `LD8/P5Free.lean` (Lemma C1 Case 1c & Case 2 connectivity) |
| `SimpleGraph.Preconnected.exists_adj_of_nontrivial` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:746` | Extract initial edge `uv` in connected `K` on `m ≥ 5` vertices (`LD8/P5Free.lean`) |
| `SimpleGraph.ConnectedComponent.maximal_connected_induce_supp` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:691` | `(c.maximal_connected_induce_supp).1` gives `(G₀.induce c.supp).Connected` for Lemma C2 (`LD8/P5Free.lean`) |
| `SimpleGraph.Walk.toPath` | `Combinatorics/SimpleGraph/Paths.lean:866` | Optional walk-to-path reduction if starting from `Reachable` (`LD8/P5Free.lean`) |
| `Finset.card_biUnion` | `Algebra/BigOperators/Group/Finset/Basic.lean:973` | Exact disjoint-union cardinality `(R3.biUnion A).card = ∑ u ∈ R3, (A u).card` in Lemma C3 (`LD8/CaseU_Le2_D8.lean`) |

### 4.2 Clean Sequential Replay Script Spec (`STRC6/ld8/replay.sh`)

Modeled directly on verified `STRC6/ld10/replay.sh` (including all `CRITIQUE_1B.md` `MINOR-1` pre-flight and post-build guards):
1. **Pre-build immutability check (Gate 0):** `sha256sum -c HASHES.sha256` on `cckp43`, `ld3`, and `ld10`.
2. **Pre-flight upstream `.olean` check:** Verify all 7 `CCKP43` `.olean`s (`/tmp/cckp43/CCKP43/`), 10 `LD3` `.olean`s (`/tmp/ld3/LD3/`), and 6 `LD10` `.olean`s (`/tmp/ld10/LD10/`) exist (rebuilding missing `LD3`/`LD10` via `env -u SRC .../replay.sh` or failing cleanly).
3. **Sequential compile:** `export LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/cckp43:/tmp/ld3:/tmp/ld10:/tmp/ld8"`, compiling one module at a time via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` invoking `lean -j1 -M 3000 -s 65536 -R /workspace/research/STRC6/ld8/src -o /tmp/ld8/LD8/${mod}.olean` in topological order:
   `MODULES=(CommonP3u P5Free CaseU_Le2_D8 CaseU5_SumExact CaseU5_D8 ExtR3 CaseU3_D8 CaseU4_D8 Main Sanity)`.
4. **Post-build immutability re-check:** Re-run `sha256sum -c HASHES.sha256` on `cckp43`, `ld3`, and `ld10`.

### 4.3 Mandatory Verification Gates (Matching `LD10/VERIFY_1B.md`)

- **Gate 1 (Axiom Audit):** `#print axioms` on every public declaration in `LD8` (including all 3 headline theorems, all 4 sharpness/sanity theorems, and all internal theorems `case_U_le_2_d8`, `case_U_eq_3_d8`, `case_U_eq_4_d8`, `case_U_eq_5_d8`, `extR3_vertex_cover_criterion`) must be strictly `⊆ {propext, Classical.choice, Quot.sound}` (zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
- **Gate 2 (Static Hygiene — Core & Extended, Including Comments):** `0` matches across `STRC6/ld8/src/LD8/*.lean` for both core (`sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque|debug|axiom |import Mathlib\.Tactic|import Mathlib$|#eval`) and extended (`set_option|local instance|attribute\s*\[.*instance|interval_cases|\baxiom\b|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|macro|elab|syntax`) grep patterns, and `find /workspace/research/STRC6/ld8 -name '*.olean'` returns `0`.
- **Gate 3 (Statement Purity & `DecidableRel` Isolation):** `pp.explicit true` check on `c6free_strongClique_le_d8`, `_maxDegree_d8`, `_fin_d8` confirming zero custom definitions, zero `Classical` leakage, and direct application to a computable `DecidableRel` test graph outside `open scoped Classical`.
- **Gate 4 (Tamper Tests):** At minimum: `5 * Δ - 10 → 4 * Δ - 10`, `8 ≤ Δ → 7 ≤ Δ` (in `Main`, `CaseU_Le2_D8`, `CaseU3_D8`, `CaseU4_D8`, `CaseU5_D8`), dropping `hC6`, and `sorry` detection.

---

## 5. Risk Register and Concrete Mitigations

| ID | Risk | Likelihood / Impact | Concrete Mitigation (Built Into Plan) |
|---|---|---|---|
| **R1** | **Peak RSS > `~260–300 MB` in `CaseU4_D8.lean` or `CaseU5_D8.lean`** (calibrated from `LD10.CaseU5_Algebra_D10` = `447 LOC / 246 MB`) | Medium / Medium | Already split `CaseU5` upfront into `CaseU5_SumExact.lean` (`≤ 200 LOC`) + `CaseU5_D8.lean` (`≤ 440 LOC`, mirroring `CRITIQUE_1B` `MAJOR-2`). If either `CaseU4_D8` or `CaseU5_D8` exceeds `270 MB` during build, apply an immediate 1-step split: factor `u4_algebraic_d8` into `CaseU4_Algebra_D8.lean` (keeping `case_U_eq_4_d8` dispatch in `CaseU4_D8.lean`) or split `CaseU5_D8` into `CaseU5_N43.lean` (`|N| ∈ {3, 4}`) + `CaseU5_N2.lean` (`|N| = 2`). |
| **R2** | **`DecidableRel` / `DecidableEq` instance diamond in `Main.lean` or `Sanity.lean`** (`LD10/CRITIQUE_1B.md` `MAJOR-1`) | Low / High | `LD8/Main.lean` copies `LD10/Main.lean`'s verified `Nat.card` bridge outside `open scoped Classical` verbatim. `LD8/Sanity.lean` declares computable `instDecidableRelHairyK5DeltaAdj` ONLY on `hairyK5Delta`, declares **zero** `DecidableRel` instances on `f1Witness6`, uses `degree_lt_card_verts` inside `section ClassicalSanity`, and proves `hC₀ : C₀ = {0,1,2,3,4}` by `by ext x; simp [C₀]` (never `rfl`). |
| **R3** | **Verbose pairwise-distinctness boilerplate inflating `ExtR3.lean` or `CaseU3_D8.lean`** (as happened in `LD10/CaseU4_K3.lean`: `999 LOC / 232 MB`) | Medium / Low | Extract `false_of_six_cycle_ld8` once in `CommonP3u.lean` AND private `nodup_six_of_disj` / `p4_to_c6` / `p5_to_c6` helpers in `ExtR3.lean`; keep `ExtR3.lean` strictly separate from `CaseU3_D8.lean`. Even if `ExtR3.lean` grows to ~600 LOC, `LD10.CaseU4_K3` proved `999 LOC` of explicit distinctness stays at only `232 MB` (`6 s`). |
| **R4** | **Connectivity / `Walk.IsPath` induction friction in `LD8/P5Free.lean` Lemma C1** (Case 1c shortest path from `u` to `{x, y}` and Case 2 `Z = Z₁`) | Medium / Low | Avoid general shortest-path libraries: prove a 15-line private helper `exists_adj_crossing` ("if `K.Preconnected`, `A : Finset W` is nonempty and `A ≠ univ`, then `∃ a ∈ A, ∃ b ∉ A, K.Adj a b`") by induction on a single `Walk` from `a₀ ∈ A` to `b₀ ∉ A`! That single 15-line helper immediately discharges **both** Case 1 (getting `w`, triangle exit `z`, AND Case 1c: take `A` = component of `u` in `K - {x, y}`? Even simpler: walk from `u` to `x` via `Preconnected.exists_isPath`, induct on `p` to find the first step entering `{x, y}`!) **and** Case 2 (`A := S₀ ∪ Z₁`, no crossing edge $\implies A = \text{univ} \implies Z = Z₁$!). |
| **R5** | **Truncated `ℕ`-subtraction hazards in `CaseU4_D8` / `CaseU5_D8` / `CaseU_Le2_D8`** | Low / Medium | Every inequality in `PROOF_1C_D8.md` is already subtraction-free: Tool (2) uses `eNR ≤ 2*r ∨ eNR + 4 ≤ d + 2*r ∨ eNR + 1 ≤ d + r`; `CaseU4_D8` maximizes `4 * (dx x + cx x) + (3 - ex x)` strictly after proving `ex x ≤ 3`; `CaseU5_SumExact` uses division-free `2 * ∑ f + ... ≤ 8 * N.card + nonEdgeCount G R R`; all triggers use `≤` addition forms (`Ma + Mb + 3 ≤ Δ + dc`). |
| **R6** | **Accidental `interval_cases` / large `decide` / banned regex tokens in comments** (`LD10/CRITIQUE_1B.md` `MINOR-2`) | Low / Low | Zero `interval_cases` anywhere (always `rcases (by omega : ...)`). Only tiny scalar `decide` (e.g., `Nat.choose 5 2 = 10` or `Fin 6` literal inequalities), NEVER on graph/tuple types. Keep all Gate-2 regex tokens out of comments/docstrings too. |
| **R7** | **Upstream `.olean` staleness or accidental mutation of `cckp43`/`ld3`/`ld10`** | Low / High | `STRC6/ld8/replay.sh` runs `sha256sum -c HASHES.sha256` on all three upstream packages (`cckp43`, `ld3`, `ld10`) **both** before and after building `LD8`, and checks every upstream `.olean` exists pre-flight. |

Status: READY
