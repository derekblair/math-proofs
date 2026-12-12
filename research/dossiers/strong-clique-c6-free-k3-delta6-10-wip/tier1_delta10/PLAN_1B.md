# Lean 4 Formalization Plan: Target Theorem 1B (Tier 1 Pushdown: $k = 3$, $C_6$-Free Graphs, $\Delta \ge 10$)

- **Date:** 2026-11-29 (PST)
- **Role:** Independent paper-proof & Lean-architecture planning session (`LD10PLAN`; read-only outside `STRC6/ld10/` and `/tmp/ld10plan/`, zero Lean executions).
- **Target Theorem (Theorem 1B):** Every finite simple $C_6$-free graph $G = (V, E)$ with maximum degree $\Delta(G) \le \Delta$ and $\Delta \ge 10$ satisfies $\omega'_2(G) \le 5\Delta - 10$ (sharp at every $\Delta \ge 10$, including $\Delta = 10$, via hairy $K_5$).
- **Companion Human Proof:** [PROOF_1B_D10.md](file:///workspace/research/STRC6/ld10/PROOF_1B_D10.md) (`STATUS: READY (no GAP)`). Every module and theorem below maps 1-to-1 to Lemmas `B1`–`B11` and Theorem 1B of `PROOF_1B_D10.md` (which implement all 12 items of [d6/PDREV.md §4](file:///workspace/research/STRC6/d6/PDREV.md#L190-L271) and apply all review fixes).
- **Hard Immutability Constraint (Zero Edits to Verified Upstream Packages):**
  - **`STRC6/cckp43/src/CCKP43/*.lean` (PR #188):** strictly **READ-ONLY** (verified against `STRC6/cckp43/HASHES.sha256`, 8/8 OK).
  - **`STRC6/ld3/src/LD3/*.lean` (PR #204):** strictly **READ-ONLY** (verified against `STRC6/ld3/HASHES.sha256`, 10/10 OK). **NO `LD3` file may be modified.**
  - All new and forked Lean code lives strictly in the new package **`LD10`** at `/workspace/research/STRC6/ld10/src/LD10/*.lean`, importing unchanged `LD3` (and transitively `CCKP43`) modules.
- **Pinned Mathlib Verified Against:** `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib` (commit `0df444a3`, Lean `v4.33.1`, identical path to [ld3/PLAN.md](file:///workspace/research/STRC6/ld3/PLAN.md#L8)). Every Mathlib and `LD3` declaration cited below was verified directly by `rg` / `read_file`.
- **Memory & Module-Size Budget (`≤ ~260 MB` per module):** Calibrated directly from verified [ld3/BUILD_REPORT.md](file:///workspace/research/STRC6/ld3/BUILD_REPORT.md#L13-L25) (`LD3` modules of `97–579` LOC peaked at `140–257 MB` `peak_anon_shmem`, compiling in `1–9 s` via `run_low_lean_candidate_v3.sh 600` with `lean -j1 -M 3000 -s 65536`). Separating `P10-B` into `LD10/CaseU4_K3.lean` and the $\Delta \ge 10$ $|U| = 4$ dispatch into `LD10/CaseU4_D10.lean` keeps all 5 `LD10` modules comfortably at or below **`~260 MB`**.
- **Artifact Hygiene:** All `LD10` `.lean` files live under `/workspace/research/STRC6/ld10/src/LD10/`; all compiled `.olean` artifacts live strictly under `/tmp/ld10/LD10/` (with `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/cckp43:/tmp/ld3:/tmp/ld10"`). Zero `.olean` files inside `STRC6/ld10/`. Zero `Mathlib.Tactic.*` imports and zero `interval_cases` usages.

---

## 1. Final Pure-Mathlib Theorem Statements (`LD10/Main.lean`) & `DecidableRel` Handling

All three public headline theorems live in `namespace LD10` inside `STRC6/ld10/src/LD10/Main.lean`, strictly **outside** `open scoped Classical`, using the exact `MAJOR-4` `DecidableRel` isolation pattern verified in [LD3/Main.lean](file:///workspace/research/STRC6/ld3/src/LD3/Main.lean#L16-L95) (`LD3/VERIFY.md §4.1`). Every head symbol and implicit typeclass instance in their elaborated types is **100% pure Lean/Mathlib** (`SimpleGraph`, `Fintype`, `DecidableRel`, `maxDegree`, `Walk.IsCycle`, `Walk.length`, `edgeSet`, `lineGraph.edist`, `Finset`, `Sym2`) — **zero** custom `LD10.*`/`LD3.*`/`CCKP43.*` definitions and **zero** leaked `Classical` instances:

```lean
import LD3.TutteBerge
import LD3.KST
import LD10.CaseU4_D10
import LD10.CaseU5_Algebra_D10

namespace LD10

open SimpleGraph

section ClassicalAssembly

open scoped Classical
open CCKP43 LD3

private theorem c6free_strongClique_le_d10_classical {V : Type*} [Fintype V] (G : SimpleGraph V)
    {Δ : ℕ} (hΔ : 10 ≤ Δ) (hdeg : ∀ v : V, Nat.card (G.neighborSet v) ≤ Δ)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 := by
  -- Identical to LD3/Main.lean:30-46, dispatching to unchanged LD3.case_U_le_3,
  -- LD10.case_U_eq_4_d10, and LD10.case_U_eq_5_d10!
  ...

end ClassicalAssembly

/-- **Target Theorem 1B (General Finite Vertex Type `V`, Pure Mathlib Statement):**
    Every finite simple `C₆`-free graph `G` with `G.maxDegree ≤ Δ` and `10 ≤ Δ`
    has every strong clique `C` (`lineGraph.edist ≤ 2`) of cardinality at most `5 * Δ - 10`. -/
theorem c6free_strongClique_le_d10 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 10 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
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
  exact c6free_strongClique_le_d10_classical G hΔ hdeg_nat hC6 C hC_edges hC_strong

/-- **Direct `maxDegree` Corollary:**
    For any finite simple `C₆`-free graph `G` with `10 ≤ G.maxDegree`,
    every strong clique `C` has `C.card ≤ 5 * G.maxDegree - 10`. -/
theorem c6free_strongClique_le_maxDegree_d10 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 10 ≤ G.maxDegree)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * G.maxDegree - 10 :=
  c6free_strongClique_le_d10 G hΔ le_rfl hC6 C hC_edges hC_strong

/-- **`SimpleGraph (Fin N)` Specialization (matching `LD3.c6free_strongClique_le_fin`):** -/
theorem c6free_strongClique_le_fin_d10 {N Δ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hΔ : 10 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 :=
  c6free_strongClique_le_d10 G hΔ hdeg hC6 C hC_edges hC_strong

end LD10
```

**Why this `DecidableRel` bridge works identically to `LD3/Main.lean`:**
- Outside `open scoped Classical`, `G.maxDegree` uses the caller's `[DecidableRel G.Adj]` instance.
- `Nat.card (G.neighborSet v)` takes **zero** `DecidableRel` / `Fintype` instances, breaking the `DecidableRel` vs. `Classical.decRel` diamond completely.
- Inside `section ClassicalAssembly`, `c6free_strongClique_le_d10_classical` takes **no** `[DecidableRel G.Adj]`, so `rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]` produces `hdeg' : ∀ v : V, G.degree v ≤ Δ` elaborated strictly with `Classical.decRel`, which unifies definitionally with unchanged `LD3.case_U_le_3` and new `LD10.case_U_eq_4_d10` / `LD10.case_U_eq_5_d10`.

---

## 2. Package Architecture, Module DAG, Build Order, and Memory Budget

### 2.1 Reuse of Unchanged Verified `LD3` Modules vs. New `LD10` Modules

Out of `LD3`'s 10 verified modules, **7 modules are imported unchanged** (and `LD3.CaseU5_Algebra`, `LD3.Main`, `LD3.Sanity` are not even loaded into `LD10`'s import graph, saving memory):

| Unchanged `LD3` Module (Read-Only) | Actual `LD3` LOC / Peak Mem | Declarations Reused Directly by `LD10` |
|---|---:|---|
| `LD3.Defs` | 162 / 141 MB | `IsC6Free`, `edgeInducedGraph`, `edgeInducedGraph_le`, `edgeInducedGraph_edgeFinset`, `edgeInducedGraph_degree_le`, `matchingNumber_le_five` |
| `LD3.TutteBergeEasy` | 301 / 154 MB | `delGraph`, `compHalfSum`, `delGraph_edges_zero_of_compHalfSum_zero` |
| `LD3.TutteBerge` | 361 / 172 MB | `tutte_berge_exists` |
| `LD3.CommonC6` | 434 / 165 MB | `K33_contains_C6`, `step5_bipartite_C6_common_nbrs`, `card_edgeFinset_le_sum_deg_add_del` |
| `LD3.KST` | 278 / 176 MB | `case_U_le_3` (**already takes `hΔ : 10 ≤ Δ`!**) |
| `LD3.CaseU4` | 576 / 223 MB | `exists_unique_comp_of_compHalfSum_one`, `k3_u4_accounting`, `u4_triple_inter_bound` |
| `LD3.CaseU5_Accounting` | 493 / 238 MB | `complDegIn`, `degIn_add_complDegIn`, `step4_u5_accounting`, `case_U5_compl_maxdeg_le_one` (`6 ≤ Δ`), `u5_p3weak_trigger` (`7 ≤ Δ`) |

The new package **`LD10`** consists of **5 small, focused modules** under `/workspace/research/STRC6/ld10/src/LD10/`:
1. **`LD10/CaseU4_K3.lean`** (NEW, permanent for $\Delta \ge 7$): Structural dichotomy Lemma B1 (exposing $E(H - U) = E(H[C_0])$ via finite subset-cardinality equality from `LD3.exists_unique_comp_of_compHalfSum_one`), Claims A–D (Lemmas B2–B6), and the non-double-counted edge bound `case_U_eq_4_k3_killer` (Theorem B7, $\Delta \ge 7$).
2. **`LD10/CaseU4_D10.lean`** (NEW, $\Delta \ge 10$ dispatch): Keeps `CaseU4_K3.lean` strictly under ~500 LOC / `< 245 MB` and decoupled from $\Delta \ge 10$ specifics; proves Theorem B8 (`case_U_eq_4_d10`) by dispatching $K_3$ to `LD10.case_U_eq_4_k3_killer` and closing $|E(H[C_0])| \le 2$ via `LD3.k3_u4_accounting` + `LD3.u4_triple_inter_bound` + `LD3.K33_contains_C6`.
3. **`LD10/CaseU5_Algebra_D10.lean`** (FORKED from `LD3/CaseU5_Algebra.lean` with P10-A patch): Makes `nonEdgeCount` public, strengthens Lemma 7.4 to division-free `u5_compl_nbr_sum_bound_strong` (Lemma B9), tightens `u5_subcase_B_card_one_d10` and `u5_subcase_B_card_ge_two_d10` to `≤ d_c + 7` (Lemma B10, adding the ~20-line `f a = 0` split in `hN2`), and proves `case_U_eq_5_d10` (Theorem B11, $\Delta \ge 10$). Does **not** import `LD3.CaseU5_Algebra`.
4. **`LD10/Main.lean`** (NEW): Pure-Mathlib Theorem 1B assembly (`c6free_strongClique_le_d10`, `_maxDegree_d10`, `_fin_d10`), mirroring `LD3/Main.lean` exactly.
5. **`LD10/Sanity.lean`** (NEW): Computable `hairyK5Delta` family proving sharpness at **every `Δ ≥ 10`** (`hairyK5Delta_sharp`), concrete **`Δ = 10`** witness on `Fin 35` (`|C| = 40`, `hairyK5Delta10_concrete`), `Fin 0` empty-graph non-vacuity at `Δ = 10` (`empty_graph_nonvacuity_d10`), and a `Δ = 7` `Fin 7` non-vacuity witness instantiating `LD10.case_U_eq_4_k3_killer` (`k3_killer_nonvacuity_d7`).

### 2.2 Module Dependency DAG

```mermaid
flowchart TD
    subgraph LD3RO["Unchanged Verified LD3 Modules (Read-Only, PR #204)"]
        L3Defs["LD3.Defs + LD3.TutteBergeEasy"]
        L3TB["LD3.TutteBerge"]
        L3Com["LD3.CommonC6"]
        L3KST["LD3.KST (case_U_le_3, Δ ≥ 10)"]
        L3U4["LD3.CaseU4 (exists_unique_comp, k3_u4_accounting, u4_triple_inter_bound)"]
        L3U5Acc["LD3.CaseU5_Accounting (step4, Case7A Δ ≥ 6, p3weak Δ ≥ 7)"]
    end

    subgraph LD10Pkg["New LD10 Package (STRC6/ld10/src/LD10/)"]
        U4K3["1. LD10.CaseU4_K3 (~430 LOC, ≤ 240 MB)"]
        U4D10["2. LD10.CaseU4_D10 (~290 LOC, ≤ 230 MB)"]
        U5D10["3. LD10.CaseU5_Algebra_D10 (~600 LOC, ≤ 260 MB)"]
        Main["4. LD10.Main (~98 LOC, ≤ 160 MB)"]
        Sanity["5. LD10.Sanity (~310 LOC, ≤ 185 MB)"]
    end

    L3Com --> U4K3
    L3U4 --> U4K3
    L3U4 --> U4D10
    U4K3 --> U4D10
    L3U5Acc --> U5D10
    L3TB --> Main
    L3KST --> Main
    U4D10 --> Main
    U5D10 --> Main
    Main --> Sanity
    U4K3 --> Sanity
```

### 2.3 Build Order, LOC, and Memory Budget (`≤ ~260 MB` per Module)

| Build Order | Module (`STRC6/ld10/src/LD10/`) | `PROOF_1B_D10.md` Coverage | Est. LOC | Est. Peak Anon+Shmem | Calibration Reference (`LD3/BUILD_REPORT.md`) |
|---:|---|---|---:|---:|---|
| 1 | `CaseU4_K3.lean` | §3.1–§3.3 (Lemmas B1–B6, Thm. B7, $\Delta \ge 7$) | `410–470` | `210–240 MB` | `LD3.CaseU4` (576 LOC = 223 MB); `LD3.CommonC6` (434 LOC = 165 MB) |
| 2 | `CaseU4_D10.lean` | §3.4 (Theorem B8, $\Delta \ge 10$) | `270–310` | `200–230 MB` | Second half of `LD3.CaseU4` (272 LOC, subset of 223 MB) |
| 3 | `CaseU5_Algebra_D10.lean` | §4 (Lemmas B9–B10, Thm. B11, $\Delta \ge 10$) | `590–615` | `250–260 MB` | Fork of `LD3.CaseU5_Algebra` (579 LOC = 257 MB; +25 LOC diff; see Risk R1 fallback split) |
| 4 | `Main.lean` | §5 (Theorem 1B + 2 corollaries) | `95–105` | `140–160 MB` | Mirrors `LD3.Main` (97 LOC = 140 MB) |
| 5 | `Sanity.lean` | §1.3 & anti-vacuity ($\Delta \ge 10$, $\Delta = 10$, $K_3$ at $\Delta = 7$) | `290–330` | `170–190 MB` | Mirrors `LD3.Sanity` (382 LOC = 174 MB) |
| **Total / Max** | **5 new modules** | **All of Theorem 1B ($\Delta \ge 10$)** | **`1,655–1,830`** | **max `≤ ~260 MB`** | **Total compile time `~20–25 s` sequentially** |

---

## 3. Verified Pinned-Mathlib, `LD3`, and `CCKP43` API Reference

Every declaration below was directly verified by `rg` / `read_file` against pinned Mathlib (`/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib/`, commit `0df444a3`, Lean `v4.33.1`), verified read-only `LD3` (`/workspace/research/STRC6/ld3/src/LD3/`), and verified read-only `CCKP43` (`/workspace/research/STRC6/cckp43/src/CCKP43/`).

### 3.1 Pinned Mathlib Declarations Used in `LD10`

| Declaration | Verified `Mathlib/...` File & Line | Role in `LD10` |
|---|---|---|
| `Finset.card_pos` / `one_le_card` | `Data/Finset/Card.lean:78, 79` | Extract witnesses from nonempty sets in `CaseU4_K3`, `CaseU4_D10`, `CaseU5_Algebra_D10` |
| `Finset.card_insert_of_notMem` / `card_insert_le` | `Data/Finset/Card.lean:104, 109` | Cardinality of 2/3-element Finsets and `E_5 ⊆ {s(p,q), s(q,r), s(r,p)}` (`|E_5| ≤ 3`) |
| `Finset.card_image_le` / `card_image_of_injOn` | `Data/Finset/Card.lean:230, 236` | Edge-count bounds `E_1..E_4` in `CaseU4_K3` and `E_img` cardinality in Lemma B1 |
| `Finset.eq_of_subset_of_card_le` | `Data/Finset/Card.lean:282` | Lemma B1 (`E_img = (delGraph H U).edgeFinset` and `E(H[C₀]) = {s(p',q'), s(q',r'), s(r',p')}`), Claim D3 (`N_G(w) ∩ C₀ = C₀`) |
| `Finset.card_union_le` | `Data/Finset/Card.lean:576` | 5-way edge-cover bound `|E(H)| ≤ |E_1| + ... + |E_5|` in Theorem B7 (`CaseU4_K3`) |
| `Finset.card_sdiff_add_card_eq_card` | `Data/Finset/Card.lean:592` | `|C₀ \ (N_G(w) ∩ C₀)| ≥ 2` in Claim A; `|U \ U_{≥2}| + |U_{≥2}| = 4` in Thm. B7; `|U \ B| = 5 - |B|` in `CaseU5_Algebra_D10` |
| `Finset.card_eq_one` / `card_eq_two` / `card_eq_three` | `Data/Finset/Card.lean:680, 783, 789` | Extract `{p, q, r}` in Lemma B1; `C₀.erase p' = {q', r'}` in `k3_reorder_from_mem`; `{u₁, u₂}` in Claim D3; unique edge in Subcase 4.1B |
| `Finset.one_lt_card` / `two_lt_card` | `Data/Finset/Card.lean:734, 814` | Pick distinct `w₁, w₂ ∈ N_u^0` (Claims A, B); refute `3 ≤ U_{≥2}.card` (Claim D2); Subcases 4.1A/B |
| `Finset.exists_max_image` / `exists_min_image` | `Data/Finset/Max.lean:528, 534` | Max `c_x` in Subcase 4.1A (`CaseU4_D10`); min-slack `c ∈ B` & `exists_two_min_image` (`CaseU5_Algebra_D10`) |
| `Finset.card_biUnion_le` | `Algebra/BigOperators/Group/Finset/Basic.lean:976` | Bound `|E_1|, |E_3|, |E_4|` via `biUnion` over `U_{≥2}` / `W` in Theorem B7 (`CaseU4_K3`) |
| `Finset.sum_le_sum_of_subset` | `Algebra/Order/BigOperators/Group/Finset.lean:446` | `2 ≤ nonEdgeCount G N N` in `f a = 0` branch of `CaseU5_Algebra_D10` + subset sums |
| `Sym2.map` / `Sym2.map.injective` | `Data/Sym/Sym2.lean:252, 273` | Embed `(H.induce C₀).edgeFinset` into `(delGraph H U).edgeFinset` in Lemma B1 and `E_2` in Thm. B7 |
| `SimpleGraph.mem_edgeFinset` / `card_edgeFinset_le_card_choose_two` | `Combinatorics/SimpleGraph/Finite.lean:68, 144` | `C₀.card = 3` in Lemma B1; non-double-counted `|E_2| ≤ W.card.choose 2` in Theorem B7 |
| `SimpleGraph.card_neighborSet_eq_degree` / `degree_le_maxDegree` | `Combinatorics/SimpleGraph/Finite.lean:246, 483` | `DecidableRel` isolation bridge via `Nat.card (G.neighborSet v) ≤ Δ` in `LD10/Main.lean` |
| `SimpleGraph.maxDegree_le_of_forall_degree_le` / `maxDegree_bot_eq_zero` | `Combinatorics/SimpleGraph/Finite.lean:495, 507` | Exact `maxDegree = Δ` for `hairyK5Delta` and `Fin 0` check in `LD10/Sanity.lean` |
| `SimpleGraph.sum_degrees_eq_twice_card_edges` | `Combinatorics/SimpleGraph/DegreeSum.lean:102` | Exact edge count `(hairyK5DeltaEdges Δ).card = 5 * Δ - 10` in `LD10/Sanity.lean` |
| `SimpleGraph.induce_adj` | `Combinatorics/SimpleGraph/Maps.lean:230` | Induced-graph adjacency on `C₀`, `W`, `U` |
| `SimpleGraph.lineGraph` / `SimpleGraph.edist` | `Combinatorics/SimpleGraph/LineGraph.lean:34`, `Metric.lean:55` | Pure-Mathlib strong-clique statements in `LD10/Main.lean` & `LD10/Sanity.lean` |

### 3.2 Reused Verified `LD3` & `CCKP43` Declarations (Strict Read-Only)

| Declaration | Verified Source `file:line` | Role in `LD10` |
|---|---|---|
| `CCKP43.IsStrongCliqueSet` / `strongAdj_iff_lineGraph_edist_le_two` | `CCKP43/Defs.lean:30, 79` | Strong-clique predicate & pure-Mathlib `lineGraph.edist ≤ 2` bridge |
| `CCKP43.list_to_isCycle` / `isCycle_exists_two_adj` | `CCKP43/Defs.lean:424, 511` | 6-cycle refutations in Claims A–D3 (`CaseU4_K3`); `C₆`-freeness of `hairyK5Delta` (`Sanity`) |
| `LD3.IsC6Free` / `edgeInducedGraph` / `_le` / `_edgeFinset` / `_degree_le` | `LD3/Defs.lean:22, 36, 42, 47, 57` | Ambient spanning subgraph `H = (V, S)` on `V` (Finding F7) |
| `LD3.matchingNumber_le_five` | `LD3/Defs.lean:146` | Step 1 (`μ(H) ≤ 5`) in `LD10/Main.lean` |
| `LD3.delGraph` / `compHalfSum` / `delGraph_edges_zero_of_compHalfSum_zero` | `LD3/TutteBergeEasy.lean:18, 23, 279` | `H - U` definition and edgeless reduction for Subcase 4.0 and `|U| = 5` |
| `LD3.tutte_berge_exists` | `LD3/TutteBerge.lean:265` | Step 2 Tutte–Berge barrier `U` in `LD10/Main.lean` |
| `LD3.K33_contains_C6` / `step5_bipartite_C6_common_nbrs` / `card_edgeFinset_le_sum_deg_add_del` | `LD3/CommonC6.lean:17, 124, 429` | Claim C (`step5`), Subcase 4.0 (`card_edgeFinset_le_sum_deg_add_del`), Subcases 4.1A/B (`K33_contains_C6`) |
| `LD3.case_U_le_3` | `LD3/KST.lean:242` | Directly closes `|U| ∈ {0, 1, 2, 3}` for **`10 ≤ Δ`** in `LD10/Main.lean` (unchanged!) |
| `LD3.exists_unique_comp_of_compHalfSum_one` | `LD3/CaseU4.lean:33` | Reused inside Lemma B1 (`exists_unique_comp_k3_or_le_two`) in `LD10/CaseU4_K3.lean` |
| `LD3.k3_u4_accounting` / `u4_triple_inter_bound` | `LD3/CaseU4.lean:124, 271` | Reused verbatim in `LD10/CaseU4_D10.lean` for `|E(H[C₀])| ≤ 2` |
| `LD3.complDegIn` / `degIn_add_complDegIn` / `step4_u5_accounting` | `LD3/CaseU5_Accounting.lean:16, 19, 57` | Reused verbatim in `LD10/CaseU5_Algebra_D10.lean` |
| `LD3.case_U5_compl_maxdeg_le_one` (`6 ≤ Δ`) / `u5_p3weak_trigger` (`7 ≤ Δ`) | `LD3/CaseU5_Accounting.lean:208, 415` | Reused verbatim in `LD10/CaseU5_Algebra_D10.lean` (`case_U_eq_5_d10`) |

---

## 4. Module-by-Module Specification (Exact Signatures, Targeted Imports, Proof Sketches)

**Strict hygiene rules across all 5 modules:**
- Targeted imports **only** — zero `import Mathlib`, zero `import Mathlib.Tactic.*`.
- Zero `interval_cases` anywhere (use `rcases (by omega : ...) with ...` + `decide`/`omega`, following `LD3` `MAJOR-1`).
- Zero `sorry`, `admit`, `native_decide`, `axiom`, `#eval`, `set_option`, `local instance`.
- Internal Modules 1–3 (`CaseU4_K3`, `CaseU4_D10`, `CaseU5_Algebra_D10`) use `open scoped Classical` and take `hdeg : ∀ v : V, G.degree v ≤ Δ`, matching `LD3` Modules 5–8; Module 4 (`Main`) isolates `Classical` inside `section ClassicalAssembly`; Module 5 (`Sanity`) defines computable `DecidableRel` for `hairyK5Delta` outside `Classical`.

---

### Module 1: `LD10/CaseU4_K3.lean` (`~410–470` LOC, Est. Peak `210–240 MB`)

- **Imports:** `LD3.CommonC6`, `LD3.CaseU4` (strictly targeted; zero `Mathlib.Tactic.*`, zero `interval_cases`).
- **Purpose:** Complete, permanent Lean formalization of **Lemma P10-B** (`PROOF_1B_D10.md` §3.1–§3.3: Lemmas B1–B6 + Theorem B7, valid for **all `7 ≤ Δ`**). Applies all `PDREV.md` fixes: explicit `E(H - U) = E(H[C₀])` (`hdel_mem`), Finding F7 ambient complement `I₀ := (Finset.univ \ U) \ C₀`, non-double-counted `|E(H[W])| ≤ W.card.choose 2`, and isolated module sizing.

```lean
import LD3.CommonC6
import LD3.CaseU4

namespace LD10

open scoped Classical
open SimpleGraph CCKP43 LD3

/-! ### Private K₃ Helpers (~35 LOC total) -/

private lemma k3_adj_of_ne {V : Type*} {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsStrongCliqueSet G S) {C₀ : Finset V} {p q r : V}
    (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {x y : V} (hx : x ∈ C₀) (hy : y ∈ C₀) (hxy : x ≠ y) :
    (edgeInducedGraph G S hS.1).Adj x y ∧ G.Adj x y
-- Proof: substitute `hC₀`, case-split `x, y ∈ {p, q, r}` (9 cases: 3 diagonal contradict `hxy`,
-- 6 off-diagonal match `hpqH`/`hqrH`/`hrpH` or `.symm`); apply `edgeInducedGraph_le` for `G.Adj`.

private lemma exists_third_in_k3 {V : Type*} {C₀ : Finset V} {p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    {p' q' : V} (hp' : p' ∈ C₀) (hq' : q' ∈ C₀) (hne : p' ≠ q') :
    ∃ r' ∈ C₀, r' ≠ p' ∧ r' ≠ q'
-- Proof: `((C₀.erase p').erase q').card = 1` via `card_erase_of_mem`, extract `r'` via `Finset.card_pos`.

private lemma k3_reorder_from_mem {V : Type*} {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsStrongCliqueSet G S) {C₀ : Finset V} {p q r : V}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {p' : V} (hp' : p' ∈ C₀) :
    ∃ q' r' : V, p' ≠ q' ∧ p' ≠ r' ∧ q' ≠ r' ∧ C₀ = {p', q', r'} ∧
      (edgeInducedGraph G S hS.1).Adj p' q' ∧
      (edgeInducedGraph G S hS.1).Adj q' r' ∧
      (edgeInducedGraph G S hS.1).Adj r' p'
-- Proof: `(C₀.erase p').card = 2`, apply `Finset.card_eq_two` (Card.lean:783) to get `q' ≠ r'`,
-- verify `C₀ = {p', q', r'}` by `ext`, and obtain the 3 `H`-edges from `k3_adj_of_ne`.

private lemma exists_distinct_mem_of_card_union_ge_two {V : Type*} {A B : Finset V}
    (hA : A.Nonempty) (hB : B.Nonempty) (h2 : 2 ≤ (A ∪ B).card) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b
-- Proof: if `2 ≤ B.card`, pick `a ∈ A` and `b ∈ B.erase a`; else `B = {b}` (`card_eq_one`),
-- so `(A.erase b).Nonempty`, pick `a ∈ A.erase b`.

/-! ### Lemma B1: Structural Dichotomy at `compHalfSum H U = 1` (~55 LOC) -/

/-- **Lemma B1 (`PROOF_1B_D10.md` §3.1):** Reuses `LD3.exists_unique_comp_of_compHalfSum_one`
    and exposes BOTH the explicit `E(H - U) = E(H[C₀])` membership property (`hdel_mem`)
    AND the dichotomy `|E(H[C₀])| ≤ 2 ∨ H[C₀] ≅ K₃`. -/
theorem exists_unique_comp_k3_or_le_two {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) (h1 : compHalfSum H U = 1) :
    ∃ (C₀ : Finset V),
      Disjoint U C₀ ∧ C₀.card ≤ 3 ∧
      (H.induce (C₀ : Set V)).edgeFinset.card ≤ 3 ∧
      (delGraph H U).edgeFinset.card = (H.induce (C₀ : Set V)).edgeFinset.card ∧
      (∀ x y : V, x ∉ U → y ∉ U → H.Adj x y → x ∈ C₀ ∧ y ∈ C₀) ∧
      ((H.induce (C₀ : Set V)).edgeFinset.card ≤ 2 ∨
       ∃ p q r : V, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ C₀ = {p, q, r} ∧
         H.Adj p q ∧ H.Adj q r ∧ H.Adj r p)
-- Proof sketch:
-- 1. Call `obtain ⟨C₀, hdisj, hcard, he_le, hdel⟩ := LD3.exists_unique_comp_of_compHalfSum_one H U h1`.
-- 2. Explicit `E(H - U) = E(H[C₀])`: define `ι : (C₀ : Set V) → delVerts := ⟨x.1, mem_univ _, disjoint_right.mp hdisj x.2⟩`,
--    `E_img := (H.induce C₀).edgeFinset.image (Sym2.map ι)`. Show `E_img ⊆ (delGraph H U).edgeFinset`
--    and `E_img.card = (H.induce C₀).edgeFinset.card` (`card_image_of_injOn` + `Sym2.map.injective`).
--    By `Finset.eq_of_subset_of_card_le` (Card.lean:282) + `hdel`, `E_img = (delGraph H U).edgeFinset`.
--    Any `x, y ∉ U` with `H.Adj x y` gives `s(⟨x,_⟩, ⟨y,_⟩) ∈ E_img`, yielding `x ∈ C₀ ∧ y ∈ C₀`.
-- 3. Dichotomy: `rcases (by omega : eC₀ ≤ 2 ∨ eC₀ = 3) with hle2 | heq3`. When `eC₀ = 3`,
--    `card_edgeFinset_le_card_choose_two` + 4-way `rcases` on `C₀.card ∈ {0,1,2,3}` forces `C₀.card = 3`.
--    `Finset.card_eq_three` (Card.lean:789) yields distinct `p, q, r` with `C₀ = {p, q, r}`.
--    Show `(H.induce C₀).edgeFinset ⊆ {s(p', q'), s(q', r'), s(r', p')}` (looplessness + `Sym2.ind`),
--    whose card is `≤ 3` (`card_insert_le`), so `Finset.eq_of_subset_of_card_le` forces equality,
--    extracting `H.Adj p q ∧ H.Adj q r ∧ H.Adj r p`.

/-! ### Lemmas B2–B6: Claims A–D for `H[C₀] ≅ K₃` (~240 LOC total) -/

/-- **Lemma B2 (`PROOF_1B_D10.md` §3.2, Claim A):** `u ∈ U_{≥2} → (G.neighborFinset u ∩ C₀).Nonempty`. -/
lemma u4_k3_claimA_nonempty_C0_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {u : V} (hu : u ∈ U)
    (hNu : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ C₀)).card) :
    (G.neighborFinset u ∩ C₀).Nonempty
-- Proof: Suppose empty (`∀ z ∈ C₀, ¬ G.Adj u z`). For any `w ∈ N_u^0`, if `|N_G(w) ∩ C₀| ≤ 1`,
-- `card_sdiff_add_card_eq_card` gives `2 ≤ (C₀ \ (N_G(w) ∩ C₀)).card`; `one_lt_card` picks distinct
-- `a, b ∈ C₀` non-adj to `w`, contradicting `hS.2` on `s(u, w), s(a, b) ∈ S`. Thus `2 ≤ |N_G(w) ∩ C₀|`.
-- Pick distinct `w₁, w₂ ∈ N_u^0` (`one_lt_card`), `p' ∈ N_G(w₁) ∩ C₀`, `q' ∈ (N_G(w₂) ∩ C₀).erase p'`,
-- and `r'` via `exists_third_in_k3`; close `CCKP43.list_to_isCycle [u, w₁, p', r', q', w₂]`.

/-- **Lemma B3 (`PROOF_1B_D10.md` §3.2, Claim B):** `c_u = 1` rigidity on `N_u^0`. -/
lemma u4_k3_claimB_unique_C0_nbr {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {u : V} (hu : u ∈ U)
    (hNu : 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ C₀)).card)
    (hCu : G.neighborFinset u ∩ C₀ = {p}) :
    ∃ qu : V, (qu = q ∨ qu = r) ∧
      ∀ w ∈ (edgeInducedGraph G S hS.1).neighborFinset u ∩ ((Finset.univ \ U) \ C₀),
        G.Adj w qu ∧ G.neighborFinset w ∩ ({q, r} : Finset V) = {qu}
-- Proof: (1) `hS.2` on `s(u, w)` and `s(q, r)` with `¬ G.Adj u q, ¬ G.Adj u r` forces `G.Adj w q ∨ G.Adj w r`.
-- (2) Distinct `w₁, w₂ ∈ N_u^0` with `G.Adj w₁ q ∧ G.Adj w₂ r` close `list_to_isCycle [u, w₁, q, p, r, w₂]`.
-- (3) Pick distinct `w₀, w₁ ∈ N_u^0` (`one_lt_card`); split `G.Adj w₀ q ∨ G.Adj w₀ r` to fix `qu ∈ {q, r}` uniformly.

/-- **Lemma B4 (`PROOF_1B_D10.md` §3.2, Claim C):** `U_{≥2}` is a clique in `G[U]`. -/
lemma u4_k3_claimC_Uge2_clique {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {u v : V}
    (hu : u ∈ U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ ((Finset.univ \ U) \ C₀)).card)
    (hv : v ∈ U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ ((Finset.univ \ U) \ C₀)).card)
    (huv : u ≠ v) :
    G.Adj u v
-- Proof: Suppose `¬ G.Adj u v`. `LD3.step5_bipartite_C6_common_nbrs` on `I₀ := (Finset.univ \ U) \ C₀`
-- gives `1 ≤ (S_u^0 ∩ S_v^0).card`; pick `x ∈ S_u^0 ∩ S_v^0`. Claim A gives `C_u.Nonempty`, `C_v.Nonempty`.
-- - If `2 ≤ (C_u ∪ C_v).card`: pick distinct `p' ∈ C_u, q' ∈ C_v` (`exists_distinct_mem_of_card_union_ge_two`),
--   `r'` (`exists_third_in_k3`), close `list_to_isCycle [u, p', r', q', v, x]`.
-- - If `(C_u ∪ C_v).card = 1`: `C_u = C_v = {p'}` (`card_eq_one`). Reorder `C₀ = {p', q', r'}`
--   (`k3_reorder_from_mem`), apply Claim B to `v` to get `q_v ∈ {q', r'}`, pick `y ∈ N_v^0.erase x`,
--   close `list_to_isCycle [u, x, v, y, q_v, p']`.

/-- **Lemma B5 (`PROOF_1B_D10.md` §3.2, Claim D1):** Distinct `u₁, u₂ ∈ U_{≥2}` have distinct `C₀`-neighbors. -/
lemma u4_k3_claimD_pair_distinct_C0_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    {u₁ u₂ : V}
    (hu₁ : u₁ ∈ U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ ((Finset.univ \ U) \ C₀)).card)
    (hu₂ : u₂ ∈ U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ ((Finset.univ \ U) \ C₀)).card)
    (h12 : u₁ ≠ u₂) :
    ∃ p' ∈ G.neighborFinset u₁ ∩ C₀, ∃ q' ∈ G.neighborFinset u₂ ∩ C₀, p' ≠ q'
-- Proof: By Claim A + `exists_distinct_mem_of_card_union_ge_two`, assume for contradiction `C_{u₁} = C_{u₂} = {p'}`.
-- Reorder `C₀ = {p', q', r'}` (`k3_reorder_from_mem`); apply Claim B to `u₁, u₂` for `q₁, q₂ ∈ {q', r'}`.
-- Pick `x ∈ N_{u₁}^0` and `y ∈ N_{u₂}^0.erase x`.
-- - If `q₁ = q₂`: close `list_to_isCycle [u₁, p', u₂, y, q₁, x]`.
-- - If `q₁ ≠ q₂`: Claim C gives `G.Adj u₁ u₂`; close `list_to_isCycle [u₁, x, q₁, q₂, y, u₂]`.

/-- **Lemma B6 (`PROOF_1B_D10.md` §3.2, Claims D2 & D3):** `|U_{≥2}| ≤ 2` and when `|U_{≥2}| = 2`,
    every `w ∈ U \ U_{≥2}` sees at most 2 vertices of `C₀`. -/
lemma u4_k3_claimD_card_le_two_and_other_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U C₀ : Finset V} (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p) :
    let I₀ := (Finset.univ \ U) \ C₀
    let Uge2 := U.filter fun x => 2 ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card
    Uge2.card ≤ 2 ∧
    (Uge2.card = 2 → ∀ w ∈ U \ Uge2, (G.neighborFinset w ∩ C₀).card ≤ 2)
-- Proof:
-- (D2) Suppose `3 ≤ Uge2.card`; `Finset.two_lt_card` picks distinct `u₁, u₂, u₃ ∈ Uge2`;
--      Claim D1 gives distinct `p' ∈ C_{u₁}, q' ∈ C_{u₂}`; `exists_third_in_k3` gives `r'`;
--      Claim C gives `G.Adj u₂ u₃, G.Adj u₃ u₁`; close `list_to_isCycle [u₁, p', r', q', u₂, u₃]`.
-- (D3) Given `Uge2.card = 2`, `Finset.card_eq_two` picks distinct `u₁, u₂ ∈ Uge2`. If `3 ≤ (N_G(w) ∩ C₀).card`,
--      `Finset.eq_of_subset_of_card_le` gives `N_G(w) ∩ C₀ = C₀`. Claim D1 + `exists_third_in_k3` + Claim C
--      close `list_to_isCycle [u₁, u₂, q', w, r', p']`.

/-! ### Theorem B7: Exact Non-Double-Counted Edge Bound (Lemma P10-B, Valid for ALL `Δ ≥ 7`, ~90 LOC) -/

/-- **Theorem B7 (`PROOF_1B_D10.md` §3.3, Lemma P10-B):**
    When `|U| = 4`, `H[C₀] ≅ K₃`, and `E(H - U) = E(H[C₀])`, `|S| ≤ max(2Δ+10, Δ+18, 25) ≤ 5Δ - 10`
    for ALL `7 ≤ Δ`. Counts `E(H[W])` ONCE (`≤ W.card.choose 2`), never double-counted. -/
theorem case_U_eq_4_k3_killer {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 4) (hdisj : Disjoint U C₀)
    {p q r : V} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hC₀ : C₀ = {p, q, r})
    (hpqH : (edgeInducedGraph G S hS.1).Adj p q)
    (hqrH : (edgeInducedGraph G S hS.1).Adj q r)
    (hrpH : (edgeInducedGraph G S hS.1).Adj r p)
    (hdel_mem : ∀ x y : V, x ∉ U → y ∉ U → (edgeInducedGraph G S hS.1).Adj x y → x ∈ C₀ ∧ y ∈ C₀) :
    S.card ≤ 5 * Δ - 10
-- Proof sketch (zero `delGraph` subtype coercions, zero double counting of `E(H[W])`, zero `interval_cases`):
-- 1. Set `H := edgeInducedGraph G S hS.1`, `I₀ := (Finset.univ \ U) \ C₀`,
--    `Uge2 := U.filter (fun x => 2 ≤ (H.neighborFinset x ∩ I₀).card)`, `W := U \ Uge2`.
--    Then `Uge2.card + W.card = 4` (`card_sdiff_add_card_eq_card`).
-- 2. Define the 5 edge subsets of `H.edgeFinset`:
--    - `E₁ := H.edgeFinset.filter fun e => ∃ u ∈ Uge2, u ∈ e`
--    - `E₂ := H.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ W`
--    - `E₃ := H.edgeFinset.filter fun e => (∃ w ∈ W, w ∈ e) ∧ (∃ z ∈ C₀, z ∈ e)`
--    - `E₄ := H.edgeFinset.filter fun e => (∃ w ∈ W, w ∈ e) ∧ (∃ z ∈ I₀, z ∈ e)`
--    - `E₅ := H.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ C₀`
-- 3. Show `H.edgeFinset ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ (E₄ ∪ E₅)))` via `Sym2.ind` + `by_cases` using `hdel_mem`
--    when both endpoints lie outside `U`. Apply `Finset.card_union_le` (Card.lean:576) 4 times:
--    `S.card = H.edgeFinset.card ≤ E₁.card + E₂.card + E₃.card + E₄.card + E₅.card`.
-- 4. Bound each term:
--    - `E₁.card ≤ Uge2.card * Δ` (`E₁ ⊆ Uge2.biUnion (fun u => (H.neighborFinset u).image (s(u, ·)))`
--      + `Finset.card_biUnion_le` + `Finset.card_image_le` + `edgeInducedGraph_degree_le` + `hdeg`).
--    - `E₂.card ≤ W.card.choose 2` (`E₂ ⊆ (H.induce (W : Set V)).edgeFinset.image (Sym2.map Subtype.val)`
--      + `Finset.card_image_le` + `SimpleGraph.card_edgeFinset_le_card_choose_two` + `Fintype.card_coe`).
--    - `E₃.card ≤ ∑ w ∈ W, (H.neighborFinset w ∩ C₀).card` (same `biUnion` + `card_biUnion_le` + `card_image_le`).
--    - `E₄.card ≤ W.card` (same `biUnion`; every `w ∈ W = U \ Uge2` has `(H.neighborFinset w ∩ I₀).card ≤ 1`).
--    - `E₅.card ≤ 3` (`E₅ ⊆ {s(p, q), s(q, r), s(r, p)}` + `Finset.card_insert_le`).
-- 5. Invoke Lemma B6 (`hUge2_le2, hD3`), split `rcases (by omega : Uge2.card = 0 ∨ Uge2.card = 1 ∨ Uge2.card = 2)
--    with h0 | h1 | h2`:
--    - `h0` (`W.card = 4`): `Nat.choose 4 2 = 6` (`decide`), `E₃.card ≤ 4 * 3 = 12`, `S.card ≤ 25 ≤ 5 * Δ - 10` (`omega`).
--    - `h1` (`W.card = 3`): `Nat.choose 3 2 = 3` (`decide`), `E₃.card ≤ 3 * 3 = 9`, `S.card ≤ Δ + 18 ≤ 5 * Δ - 10` (`omega`).
--    - `h2` (`W.card = 2`): `Nat.choose 2 2 = 1` (`decide`), `E₃.card ≤ 2 * 2 = 4` (using `hD3` + `edgeInducedGraph_le`),
--      `S.card ≤ 2 * Δ + 10 ≤ 5 * Δ - 10` (`omega`).

end LD10
```

---

### Module 2: `LD10/CaseU4_D10.lean` (`~270–310` LOC, Est. Peak `200–230 MB`)

- **Imports:** `LD3.CaseU4`, `LD10.CaseU4_K3`, `Mathlib.Data.Finset.Max`.
- **Purpose:** Full resolution of `|U| = 4` for `10 ≤ Δ` (`PROOF_1B_D10.md` §3.4, Theorem B8), keeping `CaseU4_K3.lean` modular, permanent (`Δ ≥ 7`), and well below the `~260 MB` memory ceiling.

```lean
import LD3.CaseU4
import LD10.CaseU4_K3
import Mathlib.Data.Finset.Max

namespace LD10

open scoped Classical
open SimpleGraph CCKP43 LD3

/-- **Theorem B8 (`PROOF_1B_D10.md` §3.4):** Full refutation of `|U| = 4` for all `Δ ≥ 10`. -/
theorem case_U_eq_4_d10 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 10 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 4)
    (hTB : compHalfSum (edgeInducedGraph G S hS.1) U ≤ 1) :
    S.card ≤ 5 * Δ - 10
-- Proof sketch:
-- 1. Set `H := edgeInducedGraph G S hS.1`; split `rcases (by omega : compHalfSum H U = 0 ∨ compHalfSum H U = 1) with h0 | h1`.
-- 2. Subcase 4.0 (`h0`): `LD3.delGraph_edges_zero_of_compHalfSum_zero H U h0` +
--    `LD3.card_edgeFinset_le_sum_deg_add_del H U` gives `S.card ≤ 4 * Δ`; `10 ≤ Δ` closes via `omega`.
-- 3. Subcase 4.1 (`h1`): call `exists_unique_comp_k3_or_le_two H U h1` to obtain
--    `⟨C₀, hdisjC₀, hC₀_card, hC₀_e, hdel, hdel_mem, hdich⟩`.
--    - Right branch (`H[C₀] ≅ K₃`):
--      `exact case_U_eq_4_k3_killer (by omega : 7 ≤ Δ) hdeg hC6 hS hU hdisjC₀ hpq hpr hqr hC₀_eq hpqH hqrH hrpH hdel_mem`.
--    - Left branch (`eC₀ ≤ 2`):
--      `by_contra hlt; have hbig : 5 * Δ ≤ S.card + 9 := by omega`.
--      Call `LD3.k3_u4_accounting hdeg hS hU hdisjC₀ hC₀_card hdel`.
--      With `eC₀ ≤ 2` and `10 ≤ Δ`, `omega` directly gives `hbudget : eGU + (∑ x ∈ U, ex x) ≤ 1`!
--      Now replay `LD3/CaseU4.lean:359-574` verbatim (using `LD3.u4_triple_inter_bound` and `LD3.K33_contains_C6`):
--      - Subcase 4.1A (`eGU = 0 ∧ ∑ ex ≤ 1`): `Y.card ≥ Δ - 5 ≥ 5 ≥ 3` (`omega` at `10 ≤ Δ`) → `K33_contains_C6`.
--      - Subcase 4.1B (`eGU = 1 ∧ ∑ ex = 0`): `Y.card ≥ Δ - 7 ≥ 3` (`omega` at `10 ≤ Δ`) → `K33_contains_C6`.

end LD10
```

---

### Module 3: `LD10/CaseU5_Algebra_D10.lean` (`~590–615` LOC, Est. Peak `250–260 MB`)

- **Imports:** `LD3.CaseU5_Accounting`, `Mathlib.Data.Finset.Max`.
- **Purpose:** Forked copy of verified `LD3/CaseU5_Algebra.lean` (579 LOC, 257 MB) in `namespace LD10` with the surgical **Lemma P10-A** patch (`PROOF_1B_D10.md` §4: Lemmas B9–B10 + Theorem B11, valid for `10 ≤ Δ`). Does **not** edit `LD3/CaseU5_Algebra.lean` and does **not** import `LD3.CaseU5_Algebra.olean` (avoiding loading a 2.84 MB duplicate `.olean` into memory). Zero `Mathlib.Tactic.*`, zero `interval_cases`.

```lean
import LD3.CaseU5_Accounting
import Mathlib.Data.Finset.Max

namespace LD10

open scoped Classical
open SimpleGraph CCKP43 LD3

/-- Helper: extract the two smallest elements `a ≠ b` of a `Finset` of cardinality `≥ 2`.
    (Copied 11 LOC from `LD3/CaseU5_Algebra.lean:16-26` to avoid importing `LD3.CaseU5_Algebra`.) -/
lemma exists_two_min_image {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a ≤ f b ∧ ∀ x ∈ s, x ≠ a → x ≠ b → f b ≤ f x

/-- Ordered non-edge count `∑_{x ∈ A} |{y ∈ B | y ≠ x ∧ ¬ G.Adj x y}|` (= `2 * |E_in|` when `A = B = N`).
    **Made PUBLIC** (unlike `private` in `LD3/CaseU5_Algebra.lean:28`) because it appears in the public
    statement of Lemma B9 (`u5_compl_nbr_sum_bound_strong`). -/
noncomputable def nonEdgeCount {V : Type*} (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, (B.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card

-- Private algebraic helpers verbatim from `LD3/CaseU5_Algebra.lean:31-71`:
-- `nonEdgeCount_comm`, `nonEdgeCount_union_left`, `nonEdgeCount_union_right`, `nonEdgeCount_self_le`.

/-- **Lemma B9 (`PROOF_1B_D10.md` §4.1, P10-A Part (a)):**
    Division-free strengthened complement-neighborhood double-counting bound retaining
    `nonEdgeCount G N N = 2 * |E_in|`. -/
theorem u5_compl_nbr_sum_bound_strong {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hc : c ∈ U) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    2 * (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) + 2 * ex c +
      nonEdgeCount G N N + 2 ≤ 8 * N.card + 2 * (4 - N.card).choose 2
-- Proof sketch (2-line upgrade to `LD3/CaseU5_Algebra.lean:82-185`):
-- Identical `R := (U.erase c) \ N`, `hne_UU`, `hne_NU`, `hRR_le`, `hdeg_sum`, `hex_sum`, `hsplit_sum`.
-- Simply replace line 162 (`mG ≤ ∑ dbar + C(4-|N|, 2)`, which dropped `nonEdgeCount G N N`) with:
-- `have hmG_ub : 2 * mG + nonEdgeCount G N N ≤ 2 * (∑ x ∈ N, complDegIn G U x) + 2 * (4 - N.card).choose 2 := by omega`
-- and close with `omega`! Zero division by 2, zero extra lemmas.

/-- **Lemma B10a (`PROOF_1B_D10.md` §4.2 Case 1, `|B| = 1`):** `M_a + M_b ≤ d_c + 7`. -/
lemma u5_subcase_B_card_one_d10 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hc : c ∈ U) (hB1 : (U.filter fun x => 2 ≤ complDegIn G U x) = {c}) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧
      (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b ∧
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset b ∩ U).card + ex b) ≤
      (G.neighborFinset c ∩ U).card + 7
-- Proof: Verbatim from `LD3/CaseU5_Algebra.lean:199-344`! All three `N.card ∈ {2, 3, 4}` branches
-- already satisfy `≤ d_c + 7` (`8 ≤ 9`, `7 ≤ 8`, `7 ≤ 7`) and close with `omega`.

/-- **Lemma B10b (`PROOF_1B_D10.md` §4.2 Case 2, `|B| ≥ 2`):** `e_c ≤ 1` and `M_a + M_b ≤ d_c + 7`. -/
lemma u5_subcase_B_card_ge_two_d10 {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    (hB2 : 2 ≤ (U.filter fun x => 2 ≤ complDegIn G U x).card)
    {c : V} (hcB : c ∈ U.filter fun x => 2 ≤ complDegIn G U x)
    (hc_min : ∀ v ∈ U.filter fun x => 2 ≤ complDegIn G U x, ex c ≤ ex v) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧
      (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b ∧
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset b ∩ U).card + ex b) ≤
      (G.neighborFinset c ∩ U).card + 7
-- Proof sketch (forked from `LD3/CaseU5_Algebra.lean:360-511`, ~+20 LOC):
-- 1. `hex_c_le1 : ex c ≤ 1` verbatim from `LD3/CaseU5_Algebra.lean:361-428`.
-- 2. Call `hbound := u5_compl_nbr_sum_bound_strong G hU hmG_sum he_le hcU` and `exists_two_min_image`.
-- 3. `rcases (by omega : N.card = 2 ∨ N.card = 3 ∨ N.card = 4) with hN2 | hN3 | hN4`:
--    - `hN3` (`N.card = 3`, `d_c = 1`, need `≤ 8`) and `hN4` (`N.card = 4`, `d_c = 0`, need `≤ 7`):
--      verbatim from `LD3/CaseU5_Algebra.lean:460-511` (`omega` closes with `2 * sum + 2 * ex c + 2 ≤ 24 / 32`).
--    - `hN2` (`N.card = 2`, `d_c = 2`, need `≤ 9`):
--      `hbound` gives `2 * (f a + f b) + 2 * ex c + nonEdgeCount G N N ≤ 16`.
--      Split `by_cases hfa0 : f a = 0`:
--      - If `f a ≠ 0` (`1 ≤ f a`): `f b + ex c ≤ 7` and `ex c ≤ 1`, so `omega` closes `≤ 9`.
--      - If `f a = 0`:
--        (i) `(G.neighborFinset a ∩ U).card = 0` and `ex a = 0`;
--        (ii) `degIn_add_complDegIn G haU` gives `complDegIn G U a = 4 ≥ 2`, so `a ∈ B`,
--             and `hc_min a haB` forces `ex c = 0`;
--        (iii) `¬ G.Adj a b` (else `b ∈ G.neighborFinset a ∩ U`, contradicting card `0`);
--        (iv) `2 ≤ nonEdgeCount G N N` via `Finset.sum_le_sum_of_subset` on `{a, b} ⊆ N` + `Finset.sum_pair hab`
--             (both `b ∈ N.filter (· ≠ a ∧ ¬ G.Adj a ·)` and `a ∈ N.filter (· ≠ b ∧ ¬ G.Adj b ·)`);
--        (v) `omega` derives `f b ≤ 7` and closes `max (f c) (f a) + max (f c) (f b) ≤ 9`!

/-- **Theorem B11 (`PROOF_1B_D10.md` §4.3):** Full refutation of `|U| = 5` for all `Δ ≥ 10`. -/
theorem case_U_eq_5_d10 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 10 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    (hTB : compHalfSum (edgeInducedGraph G S hS.1) U = 0) :
    S.card ≤ 5 * Δ - 10
-- Proof: Verbatim from `LD3/CaseU5_Algebra.lean:520-577`, calling `LD3.delGraph_edges_zero_of_compHalfSum_zero`,
-- `LD3.step4_u5_accounting`, `u5_subcase_B_card_one_d10`, `u5_subcase_B_card_ge_two_d10` (giving `≤ d_c + 7`),
-- `LD3.u5_p3weak_trigger (by omega : 7 ≤ Δ)` (now `M_a + M_b + 3 ≤ d_c + 10 ≤ Δ + d_c` at `10 ≤ Δ`!),
-- and `LD3.case_U5_compl_maxdeg_le_one (by omega : 6 ≤ Δ)`.

end LD10
```

---

### Module 4: `LD10/Main.lean` (`~95–105` LOC, Est. Peak `140–160 MB`)

- **Imports:** `LD3.TutteBerge`, `LD3.KST`, `LD10.CaseU4_D10`, `LD10.CaseU5_Algebra_D10`.
- **Purpose:** Assembles unchanged `LD3` (`matchingNumber_le_five`, `tutte_berge_exists`, `case_U_le_3`) with new `LD10` (`case_U_eq_4_d10`, `case_U_eq_5_d10`) into the three pure-Mathlib Theorem 1B declarations (`c6free_strongClique_le_d10`, `c6free_strongClique_le_maxDegree_d10`, `c6free_strongClique_le_fin_d10`) given in full in **Section 1**.
- **Assembly proof (~30 LOC inside `section ClassicalAssembly`):**
  1. Convert `hdeg : ∀ v, Nat.card (G.neighborSet v) ≤ Δ` to Classical `hdeg' : ∀ v, G.degree v ≤ Δ` via `SimpleGraph.card_neighborSet_eq_degree` + `Nat.card_eq_fintype_card`.
  2. Convert `hC_edges, hC_strong` to `hS : IsStrongCliqueSet G C` via `CCKP43.strongAdj_iff_lineGraph_edist_le_two`.
  3. Set `H := edgeInducedGraph G C hS.1`; apply `LD3.matchingNumber_le_five` and `LD3.tutte_berge_exists` to get `U` with `U.card + compHalfSum H U ≤ 5`.
  4. Dispatch:
     - `U.card ≤ 3` $\to$ `LD3.case_U_le_3 hΔ hdeg' hC6 hS h3 (by change U.card + compHalfSum H U ≤ 5; omega)` (unchanged!);
     - `U.card = 4` $\to$ `LD10.case_U_eq_4_d10 hΔ hdeg' hC6 hS h4 (by change compHalfSum H U ≤ 1; omega)`;
     - `U.card = 5` $\to$ `LD10.case_U_eq_5_d10 hΔ hdeg' hC6 hS h5 (by change compHalfSum H U = 0; omega)`.
- Ends with `#print axioms` on `c6free_strongClique_le_d10`, `c6free_strongClique_le_maxDegree_d10`, `c6free_strongClique_le_fin_d10`.

---

### Module 5: `LD10/Sanity.lean` (`~290–330` LOC, Est. Peak `170–190 MB`)

- **Imports:** `LD10.Main`, `LD10.CaseU4_K3`, `Mathlib.Combinatorics.SimpleGraph.Finite`.
- **Purpose:** Anti-vacuity and sharpness checks (`S1`–`S4`) at **every `Δ ≥ 10` including `Δ = 10`** (outside `open scoped Classical`, with computable `DecidableRel (hairyK5Delta Δ).Adj` following `LD3` `MAJOR-5`), plus a `Δ = 7` non-vacuity check on `LD10.case_U_eq_4_k3_killer`.

```lean
import LD10.Main
import LD10.CaseU4_K3
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace LD10

open SimpleGraph CCKP43

/-! ### S1 & S2: Computable `hairyK5Delta Δ` Sharpness for EVERY `Δ ≥ 10` (incl. `Δ = 10`) -/

def hairyK5DeltaAdj (Δ : ℕ) (u v : Fin (5 * (Δ - 3))) : Bool :=
  (decide (u.1 < 5) && decide (v.1 < 5) && (u != v)) ||
  (decide (u.1 < 5) && decide (5 ≤ v.1) && (v.1 % 5 == u.1)) ||
  (decide (v.1 < 5) && decide (5 ≤ u.1) && (u.1 % 5 == v.1))

def hairyK5Delta (Δ : ℕ) : SimpleGraph (Fin (5 * (Δ - 3)))
instance instDecidableRelHairyK5DeltaAdj (Δ : ℕ) : DecidableRel (hairyK5Delta Δ).Adj
def hairyK5DeltaEdges (Δ : ℕ) : Finset (Sym2 (Fin (5 * (Δ - 3)))) := (hairyK5Delta Δ).edgeFinset

/-- **S1 (`hairyK5Delta_sharp`):** For EVERY `Δ ≥ 10`, hairy `K₅` on `Fin (5 * (Δ - 3))` has
    exact `maxDegree = Δ`, is `C₆`-free, has a pure-Mathlib strong clique of size `5 * Δ - 10`,
    and achieves equality in `LD10.c6free_strongClique_le_fin_d10`. -/
theorem hairyK5Delta_sharp (Δ : ℕ) (hΔ : 10 ≤ Δ) :
    (hairyK5Delta Δ).maxDegree = Δ ∧
    (¬ ∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta Δ).Walk u u), p.IsCycle ∧ p.length = 6) ∧
    (∀ e ∈ hairyK5DeltaEdges Δ, e ∈ (hairyK5Delta Δ).edgeSet) ∧
    (∀ (e₁ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₁ ∈ hairyK5DeltaEdges Δ)
       (e₂ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₂ ∈ hairyK5DeltaEdges Δ)
       (he₁ : e₁ ∈ (hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta Δ).edgeSet),
       (hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (hairyK5DeltaEdges Δ).card = 5 * Δ - 10 ∧
    (hairyK5DeltaEdges Δ).card ≤ 5 * (hairyK5Delta Δ).maxDegree - 10
-- Proof: Verbatim from `LD3/Sanity.lean:45-256` (whose degree/C₆/strong/card proofs hold for all `5 ≤ Δ`),
-- instantiating `c6free_strongClique_le_fin_d10` with `hΔ : 10 ≤ Δ`!

/-- **S2 (`hairyK5Delta10_concrete`):** Concrete `Δ = 10` (`Fin 35`, exact `maxDegree = 10`,
    `|C| = 40 = 5 * 10 - 10`) boundary witness passing through `c6free_strongClique_le_maxDegree_d10`. -/
theorem hairyK5Delta10_concrete :
    (hairyK5Delta 10).maxDegree = 10 ∧
    (hairyK5DeltaEdges 10).card = 40 ∧
    (hairyK5DeltaEdges 10).card ≤ 5 * (hairyK5Delta 10).maxDegree - 10

/-- **S3 (`empty_graph_nonvacuity_d10`):** `Fin 0` check verifying `maxDegree ≤ 10` and `∅.card ≤ 40`. -/
theorem empty_graph_nonvacuity_d10 :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 10 ∧
    (∅ : Finset (Sym2 (Fin 0))).card ≤ 5 * 10 - 10

/-! ### S4: Permanent `P10-B` (`case_U_eq_4_k3_killer`) Non-Vacuity Witness at Sharp `Δ = 7` -/

def k3WitnessAdj (u v : Fin 7) : Bool :=
  decide (4 ≤ u.1) && decide (4 ≤ v.1) && (u != v)

def k3Witness : SimpleGraph (Fin 7)
instance instDecidableRelK3WitnessAdj : DecidableRel k3Witness.Adj

section ClassicalSanity
open scoped Classical
open LD3

/-- **S4 (`k3_killer_nonvacuity_d7`):** Instantiates `LD10.case_U_eq_4_k3_killer` at `Δ = 7` on
    `k3Witness : SimpleGraph (Fin 7)` (`U = {0,1,2,3}`, `C₀ = {4,5,6} ≅ K₃`, `S = E(K₃)`),
    confirming zero vacuous hypotheses in `CaseU4_K3.lean`. -/
theorem k3_killer_nonvacuity_d7 :
    ({s((4 : Fin 7), (5 : Fin 7)), s((5 : Fin 7), (6 : Fin 7)),
      s((6 : Fin 7), (4 : Fin 7))} : Finset (Sym2 (Fin 7))).card ≤ 5 * 7 - 10
end ClassicalSanity

#print axioms hairyK5Delta_sharp
#print axioms hairyK5Delta10_concrete
#print axioms empty_graph_nonvacuity_d10
#print axioms k3_killer_nonvacuity_d7

end LD10
```

---

## 5. Risk Register and Concrete Mitigations

| ID | Risk | Severity | Exact Failure Mode | Concrete Mitigation Baked Into This Plan |
|---|---|---|---|---|
| **R1** | `LD10/CaseU5_Algebra_D10.lean` peak memory near `260 MB` | **Low–Med** | `LD3/CaseU5_Algebra.lean` (579 LOC) peaked at `257 MB`; adding ~25 LOC for the P10-A `f a = 0` branch could push peak anon+shmem slightly over `260 MB`. | (1) Do **not** import `LD3.CaseU5_Algebra.olean` (`2.84 MB`). (2) Keep the `hN2` `f a = 0` proof compact with clean local hypotheses before `omega`. (3) **Pre-designed 1-step fallback split if peak exceeds `260 MB`:** move `exists_two_min_image`, `nonEdgeCount` + its 4 helpers, and `u5_compl_nbr_sum_bound_strong` (~195 LOC) into `LD10/CaseU5_SumBound.lean`, leaving `LD10/CaseU5_Algebra_D10.lean` at ~410 LOC (projected peak `< 225 MB`). |
| **R2** | Missing `E(H - U) = E(H[C₀])` membership property from unchanged `LD3.CaseU4` | **Low** | `LD3.exists_unique_comp_of_compHalfSum_one` returns only the cardinality equality `(delGraph H U).edgeFinset.card = (H.induce C₀).edgeFinset.card`, not `∀ x y, x ∉ U → y ∉ U → H.Adj x y → x ∈ C₀ ∧ y ∈ C₀`. | **Solved without editing `LD3`:** Lemma B1 (`LD10.exists_unique_comp_k3_or_le_two`) embeds `(H.induce C₀).edgeFinset` injectively into `(delGraph H U).edgeFinset` via `Sym2.map ι` and applies `Finset.eq_of_subset_of_card_le` (`Card.lean:282`) to recover exact edge-set equality in ~15 LOC. |
| **R3** | Double-counting `E(H[W])` in `case_U_eq_4_k3_killer` | **Low** | Bounding edges of `H - U_{≥2}` via `∑_{w ∈ W} deg_{H - U_{≥2}}(w)` double-counts `E(H[W])` and weakens `Δ + 18, 25` to `Δ + 21, 31` (failing `Δ = 7, 8`). | Direct 5-way edge cover `H.edgeFinset ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅` where `E₂` maps into `(H.induce W).edgeFinset` (`≤ W.card.choose 2`), counting `E(H[W])` **once** (`2Δ + 10`, `Δ + 18`, `25 ≤ 5Δ - 10` for all `Δ ≥ 7`). |
| **R4** | `DecidableRel G.Adj` vs. `Classical.decRel` diamond in `LD10/Main.lean` | **Low** | Elaborating `G.degree v` inside a theorem with `[DecidableRel G.Adj]` in scope fails to unify with `Classical`-elaborated `LD3.case_U_le_3`, `LD10.case_U_eq_4_d10`, `LD10.case_U_eq_5_d10`. | Replicate `LD3/Main.lean`'s verified `MAJOR-4` pattern verbatim: public theorems live outside `open scoped Classical`, extract `∀ v, Nat.card (G.neighborSet v) ≤ Δ`, and delegate to `private theorem c6free_strongClique_le_d10_classical` inside `section ClassicalAssembly; open scoped Classical`. |
| **R5** | Accidental edits to `STRC6/ld3/` or missing upstream `.olean`s in `LEAN_PATH` | **Low** | Modifying any `LD3` file breaks PR #204 immutability; omitting `/tmp/ld3` or `/tmp/cckp43` from `LEAN_PATH` causes `object file not found` errors. | Build script runs `sha256sum -c /workspace/research/STRC6/ld3/HASHES.sha256` and `/workspace/research/STRC6/cckp43/HASHES.sha256` before and after build, checks `/tmp/cckp43` and `/tmp/ld3` `.olean`s (rebuilding read-only sources if absent), and exports `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/cckp43:/tmp/ld3:/tmp/ld10"`. |
| **R6** | `interval_cases` / `Mathlib.Tactic.*` hygiene violation | **Low** | Any `interval_cases` or `import Mathlib.Tactic.*` fails the static hygiene gate (`LD3` `MAJOR-1`). | Zero `interval_cases` anywhere in `LD10`; every small finite split (`C₀.card ∈ {0..3}`, `Uge2.card ∈ {0,1,2}`, `B.card ∈ {2..5}`, `N.card ∈ {2,3,4}`) uses `rcases (by omega : ...) with ...` + `decide`/`omega`. |
| **R7** | `private nonEdgeCount` visibility in forked `CaseU5_Algebra_D10.lean` | **Low** | In `LD3/CaseU5_Algebra.lean:28`, `nonEdgeCount` is `private`, which cannot appear in the public signature of `u5_compl_nbr_sum_bound_strong`. | Declare `nonEdgeCount` as a public `noncomputable def` in `LD10/CaseU5_Algebra_D10.lean` (its 4 helper lemmas remain `private`). |

---

## 6. Build Order, Replay Script Spec, Hygiene, Axiom, and Verification Gates

### 6.1 Sequential Build Order & Replay Script Specification (`STRC6/ld10/replay.sh` — for Downstream Build Session)

Compile strictly sequentially one module at a time via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` invoking `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -j1 -M 3000 -s 65536 -R /workspace/research/STRC6/ld10/src`:

```bash
#!/usr/bin/env bash
set -euo pipefail

RUN="${RUN:-/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600}"
LEAN="${LEAN:-/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean}"
SRC="${SRC:-/workspace/research/STRC6/ld10/src}"
OUT="${OUT:-/tmp/ld10}"
CCKP="${CCKP:-/tmp/cckp43}"
LD3_OUT="${LD3_OUT:-/tmp/ld3}"
MLP="${MLP:-/tmp/mlp.txt}"

# Gate 0: Verify read-only upstream immutability before compiling
(cd /workspace/research/STRC6/cckp43 && sha256sum -c HASHES.sha256)
(cd /workspace/research/STRC6/ld3 && sha256sum -c HASHES.sha256)

mkdir -p "${OUT}/LD10"
export LEAN_PATH="$(cat "${MLP}"):${CCKP}:${LD3_OUT}:${OUT}"

MODULES=(
  CaseU4_K3
  CaseU4_D10
  CaseU5_Algebra_D10
  Main
  Sanity
)

for mod in "${MODULES[@]}"; do
  echo "=== Compiling LD10.${mod} ==="
  ${RUN} "${LEAN}" -j1 -M 3000 -s 65536 -R "${SRC}" \
    -o "${OUT}/LD10/${mod}.olean" \
    "${SRC}/LD10/${mod}.lean"
done
```

### 6.2 Mandatory Verification Gates (For Downstream Build & Independent Verify Sessions)

1. **Upstream Immutability Gate:**
   - `(cd /workspace/research/STRC6/ld3 && sha256sum -c HASHES.sha256)` $\implies$ `10 / 10 OK` (zero edits to `LD3`).
   - `(cd /workspace/research/STRC6/cckp43 && sha256sum -c HASHES.sha256)` $\implies$ `8 / 8 OK` (zero edits to `CCKP43`).
   - `(cd /workspace/research/STRC6/ld10 && sha256sum -c PROOF_1B_D10.md.sha256 PLAN_1B.md.sha256)` $\implies$ `2 / 2 OK`.
2. **Memory & Compilation Gate:**
   - All 5 `LD10` modules compile with exit code `0`, `0` errors, `0` warnings, and logged `peak_anon_shmem ≤ ~260 MB` each (if `CaseU5_Algebra_D10` exceeds `260 MB`, apply Risk R1's 1-step fallback split into `CaseU5_SumBound.lean` + `CaseU5_Algebra_D10.lean`).
   - Zero `.olean` files inside `STRC6/ld10/` (`find /workspace/research/STRC6/ld10 -name '*.olean'` empty).
3. **Static Hygiene Gate (Matching `LD3/VERIFY.md §3.2`):**
   - Zero matches across `/workspace/research/STRC6/ld10/src/LD10/*.lean` for:
     - Core pattern: `\b(sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque|debug)\b|axiom |import Mathlib\.Tactic|import Mathlib$|#eval`
     - Extended pattern: `set_option|local instance|attribute\s*\[.*instance|interval_cases|\baxiom\b|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|macro|elab|syntax`
   - Only benign computable `DecidableRel` instances in `LD10/Sanity.lean` (`instDecidableRelHairyK5DeltaAdj`, `instDecidableRelK3WitnessAdj`); zero instances in Modules 1–4.
4. **Axiom Audit Gate (`#print axioms`):**
   Every declaration below must report strictly a subset of `{propext, Classical.choice, Quot.sound}`:
   - `LD10.c6free_strongClique_le_d10`
   - `LD10.c6free_strongClique_le_maxDegree_d10`
   - `LD10.c6free_strongClique_le_fin_d10`
   - `LD10.exists_unique_comp_k3_or_le_two`
   - `LD10.case_U_eq_4_k3_killer`
   - `LD10.case_U_eq_4_d10`
   - `LD10.u5_compl_nbr_sum_bound_strong`
   - `LD10.case_U_eq_5_d10`
   - `LD10.hairyK5Delta_sharp`
   - `LD10.hairyK5Delta10_concrete`
   - `LD10.empty_graph_nonvacuity_d10`
   - `LD10.k3_killer_nonvacuity_d7`
5. **Fresh Independent Verification Gate (Neon Verify):**
   - Clean from-scratch `.lean`-only rebuild of `CCKP43` (7 modules) + `LD3` (10 modules) + `LD10` (5 modules) into a fresh `/tmp/ld10v/{CCKP43,LD3,LD10}/` with zero reuse of `/tmp/cckp43`, `/tmp/ld3`, or `/tmp/ld10`, checking byte-for-byte `.olean` SHA-256 reproducibility against `LD10/BUILD_REPORT.md`;
   - Independent `AuditTypes.lean` (NO `open scoped Classical`) verifying pure-Mathlib elaborated types (with `set_option pp.explicit true`) for `c6free_strongClique_le_d10`, `_maxDegree_d10`, `_fin_d10`, `hairyK5Delta_sharp` (`∀ Δ ≥ 10`), and `hairyK5Delta10_concrete` (`Δ = 10`, `Fin 35`, `|C| = 40`), plus textbook strong-clique equivalence and no-`ℕ`-subtraction-trap check (`C.card ≤ 5 * (Δ - 2) ∧ C.card + 10 ≤ 5 * Δ`);
   - Tamper tests in `/tmp/ld10v/tamper/`: (a) lower `10 ≤ Δ` $\to$ `9 ≤ Δ` in `Main.lean` and in `CaseU4_D10.lean` / `CaseU5_Algebra_D10.lean` (must fail compilation!), (b) strengthen bound `5 * Δ - 10` $\to$ `4 * Δ - 10` (must fail!), (c) drop `hC6` or `hdeg` (must fail!), (d) drop `hdel_mem` in `CaseU4_K3.lean` (must fail!), (e) inject `sorry` (must be flagged by warning, `#print axioms`, and hygiene grep).

STATUS: READY
