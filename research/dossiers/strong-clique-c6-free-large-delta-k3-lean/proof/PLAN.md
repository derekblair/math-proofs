# Lean 4 Formalization Plan: Target Theorem 1A ($k = 3$, $C_6$-Free Graphs, $\Delta \ge 11$)

- **Date:** 2026-11-29 (PST)
- **Role:** Independent planning & paper-proof session (`LDPLAN`; read-only on all external files, zero Lean executions).
- **Target Theorem (Theorem 1A):** Every finite simple $C_6$-free graph $G = (V, E)$ with maximum degree $\Delta(G) \le \Delta$ and $\Delta \ge 11$ satisfies $\omega'_2(G) \le 5\Delta - 10$.
- **Companion Human Proof:** [PROOF_1A.md](file:///workspace/research/STRC6/ld3/PROOF_1A.md) (`STATUS: READY (no GAP)`). Every module and lemma below corresponds 1-to-1 with a proved section/lemma of `PROOF_1A.md`.
- **Reused Verified Development (Read-Only):** Verified Corrected CCKP Lemma 4.3 (PR #188) at `/workspace/research/STRC6/cckp43/src/CCKP43/*.lean` (specifically `CCKP43.Defs` and `CCKP43.Claim46_Main`: `StrongAdj`, `IsStrongCliqueSet`, `IsMatchingSet`, `strongAdj_iff_lineGraph_edist_le_two`, `isMatchingSet_of_subgraph_isMatching`, `exists_subgraph_isMatching_of_isMatchingSet`, `list_to_isCycle`, `isCycle_exists_two_adj`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`).
- **Pinned Mathlib Verified Against:** `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib` (commit `0df444a3`, Lean `v4.33.1`). Every Mathlib lemma and `file:line` cited below was directly verified by `rg` / `read_file` against this checkout.
- **Memory & Module-Size Budget:** Calibrated from `cckp43/BUILD_REPORT.md` (modules of `290–838` LOC compiled via `run_low_lean_candidate_v3.sh 600` with `lean -j1 -M 3000 -s 65536` peaked at `155–260 MB` `peak_anon_shmem`, `3–8 s` each). Every module below is strictly scoped to **`150–380` LOC** ($\ll 600$ LOC cap), targeting **`< 350 MB`** peak anonymous memory per module.
- **Artifact Hygiene:** All new Lean sources live in `/workspace/research/STRC6/ld3/src/LD3/*.lean`; all compiled `.olean` artifacts live strictly under `/tmp/ld3/LD3/` (with `LEAN_PATH` including `/tmp/cckp43:/tmp/ld3:<formal-conjectures mathlib/batteries/etc.>`). Zero `.olean` files in `STRC6/ld3/`.

---

## 1. Final Pure-Mathlib Theorem Statements (`LD3/Main.lean`)

All three headline theorems live in `namespace LD3` inside `STRC6/ld3/src/LD3/Main.lean` and contain **ZERO custom definitions** in their statements — every concept (`SimpleGraph`, `Fintype`, `maxDegree`, `Walk.IsCycle`, `Walk.length`, `edgeSet`, `lineGraph.edist`, `Finset`, `Sym2`) is pure Mathlib:

```lean
import LD3.TutteBerge
import LD3.KST
import LD3.CaseU4
import LD3.CaseU5_Algebra

namespace LD3

open scoped Classical
open SimpleGraph

/-- **Target Theorem 1A (General Finite Vertex Type `V`, Pure Mathlib Statement):**
    Every finite simple `C₆`-free graph `G` with `G.maxDegree ≤ Δ` and `11 ≤ Δ`
    has every strong clique `C` (`lineGraph.edist ≤ 2`) of cardinality at most `5 * Δ - 10`. -/
theorem c6free_strongClique_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 11 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10

/-- **Direct `maxDegree` Corollary:**
    For any finite simple `C₆`-free graph `G` with `11 ≤ G.maxDegree`,
    every strong clique `C` has `C.card ≤ 5 * G.maxDegree - 10`. -/
theorem c6free_strongClique_le_maxDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 11 ≤ G.maxDegree)
    (hC6 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 V))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 V) (_h₁ : e₁ ∈ C) (e₂ : Sym2 V) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * G.maxDegree - 10 :=
  c6free_strongClique_le G hΔ le_rfl hC6 C hC_edges hC_strong

/-- **`SimpleGraph (Fin N)` Specialization (matching `CCKP43.cckp_lemma43_fin` and `SoundnessC6_D5`):** -/
theorem c6free_strongClique_le_fin {N Δ : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hΔ : 11 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hC6 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6)
    (C : Finset (Sym2 (Fin N)))
    (hC_edges : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_strong : ∀ (e₁ : Sym2 (Fin N)) (_h₁ : e₁ ∈ C) (e₂ : Sym2 (Fin N)) (_h₂ : e₂ ∈ C)
      (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 5 * Δ - 10 :=
  c6free_strongClique_le G hΔ hdeg hC6 C hC_edges hC_strong

end LD3
```

**Design note on `[DecidableRel G.Adj]` vs. `open scoped Classical`:**
Mathlib's `SimpleGraph.maxDegree` (`Combinatorics/SimpleGraph/Finite.lean:473`) takes `[DecidableRel G.Adj]`, whereas internal proofs use `open scoped Classical` for `Finset` filtering, `edgeInducedGraph`, and `delGraph`. Inside `c6free_strongClique_le`, we immediately extract `∀ v : V, G.degree v ≤ Δ` via `SimpleGraph.degree_le_maxDegree` (`Finite.lean:483`) — and note `G.degree v` is independent of the `DecidableRel` instance (`Subsingleton.elim` on `Fintype (G.neighborSet v)` / `Finset.card_congr`) — so all downstream modules take the instance-free hypothesis `hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ` (under `open scoped Classical`), eliminating ALL `DecidableRel` diamond friction across modules!

---

## 2. Architecture, Module DAG, and Memory/LOC Budget

### 2.1 Key Simplifications Applied (Incorporating Findings F2, F5, F6, F7 + Two Major Lean Optimizations)

1. **Ambient Spanning Subgraph `H : SimpleGraph V` (Finding F7):** `edgeInducedGraph G S hS` lives directly on `V` (`Adj u v := s(u, v) ∈ S`), making `H ≤ G` a 1-line lemma, `H.edgeFinset = S` immediate, isolated vertices in `V \ V(S)` harmless (`t_C = 0`), and eliminating `r_x^{out}` completely.
2. **Exact Mathlib-Aligned `delGraph H U` for Tutte–Berge (Finding F2):** Defining `delGraph H U := ((⊤ : H.Subgraph).deleteVerts (U : Set V)).coe` matches Mathlib's `SimpleGraph.IsTutteViolator` (`Tutte.lean:36-37`) **definitionally**, removing any extra graph isomorphism between `H.induce Uᶜ` and `((⊤ : H.Subgraph).deleteVerts U).coe`.
3. **Subtraction-Free `ℕ`-Additive Accounting Everywhere (Finding F5 + Zero `ℤ`-Cast Friction):** Every inequality in `KST`, `CaseU4` (`k3_u4_accounting` with explicit `r_x^{C₀}`), and `CaseU5` is stated purely as an additive inequality in `ℕ` (e.g., `|N_x| + d_x + e_x = Δ`, `|S_x| + d_x ≤ Δ`, `min |N_u| |N_v| ≤ |S_u ∩ S_v| + 1`), discharging all arithmetic steps in 1-line `omega` calls with zero truncated-subtraction bugs!
4. **Tangent-Line KST (`10x ≤ C(x,3) + 40` and `15x ≤ C(x,3) + 70`):** Replaces discrete Jensen convexity AND isolated-vertex padding in `KST.lean` with two 6-line `ℕ`-induction lemmas, cutting `KST.lean` by ~80 LOC.
5. **Uniform Algebraic `|U| = 5` Proof via `P3_weak_C6` + Min-Slack Center `c ∈ B` (Eliminates Finding F6 & `K₄ ⊔ {4}` & Ore):** Instead of naive `Fin 5` kernel `decide` (`205,184` tuples — unfeasible, Finding F6) OR the 34-graph 20-subcase split + `K₄ ⊔ {4}` special case (`~350–450` LOC), `PROOF_1A.md §7.3` proves ALL `|U| = 5` cases for `Δ ≥ 11` uniformly in ~25 lines of algebra (choosing `c ∈ B = {x ∈ U | dbar x ≥ 2}` minimizing `e c`, proving `|B| ≥ 2 → e c ≤ 1`, and applying neighborhood double-counting + `P3_weak_C6`). **Zero `decide` reflection, zero 34-graph enumeration, zero `K₄ ⊔ {4}` special case, and zero Ore's theorem!**

### 2.2 Module Dependency DAG

```mermaid
flowchart TD
    CCKP["CCKP43.Defs + CCKP43.Claim46_Main (Verified PR #188)"]
    TUTTE["Mathlib SimpleGraph.Tutte (0df444a3)"]

    Defs["1. LD3.Defs (~210 LOC)"]
    TBEasy["2. LD3.TutteBergeEasy (~280 LOC)"]
    TB["3. LD3.TutteBerge (~320 LOC)"]
    Common["4. LD3.CommonC6 (~250 LOC)"]
    KST["5. LD3.KST (~260 LOC)"]
    U4["6. LD3.CaseU4 (~340 LOC)"]
    U5Acc["7. LD3.CaseU5_Accounting (~260 LOC)"]
    U5Alg["8. LD3.CaseU5_Algebra (~300 LOC)"]
    Main["9. LD3.Main (~170 LOC)"]
    Sanity["10. LD3.Sanity (~250 LOC)"]

    CCKP --> Defs
    Defs --> TBEasy
    TUTTE --> TBEasy
    TBEasy --> TB
    TUTTE --> TB
    Defs --> Common
    Common --> KST
    TBEasy --> KST
    Common --> U4
    TBEasy --> U4
    Common --> U5Acc
    TBEasy --> U5Acc
    U5Acc --> U5Alg
    TB --> Main
    KST --> Main
    U4 --> Main
    U5Alg --> Main
    Main --> Sanity
```

### 2.3 Module Size, Memory, and Build Order Budget

| Build Order | Module (`STRC6/ld3/src/LD3/`) | `PROOF_1A.md` Section | Est. LOC | Target Peak Anon Mem | Difficulty |
|---:|---|---|---:|---:|---|
| 1 | `Defs.lean` | §1.1, §2 | `180–240` | `< 200 MB` | Easy |
| 2 | `TutteBergeEasy.lean` | §3.1 | `240–320` | `< 250 MB` | Easy–Med |
| 3 | `TutteBerge.lean` | §3.2 | `280–360` | `< 300 MB` | Medium |
| 4 | `CommonC6.lean` | §4 | `220–280` | `< 220 MB` | Easy–Med |
| 5 | `KST.lean` | §5 | `230–290` | `< 240 MB` | Easy–Med |
| 6 | `CaseU4.lean` | §6 | `300–380` | `< 280 MB` | Medium |
| 7 | `CaseU5_Accounting.lean` | §7.1–7.2 | `230–290` | `< 230 MB` | Easy–Med |
| 8 | `CaseU5_Algebra.lean` | §7.3 | `260–340` | `< 260 MB` | Medium |
| 9 | `Main.lean` | §8 | `140–200` | `< 250 MB` | Easy |
| 10 | `Sanity.lean` | §1.3 & anti-vacuity | `220–280` | `< 250 MB` | Easy–Med |
| **Total** | **10 modules** | **All of Theorem 1A** | **`2,300–2,980`** | **max `< 300 MB` (well `< 400 MB`)** | **Zero Hard/SAT/decide** |

---

## 3. Verified Pinned-Mathlib & `CCKP43` API Reference (`0df444a3` & PR #188)

Every declaration below was inspected directly in the read-only Mathlib checkout at `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib/` (commit `0df444a3`) or the verified `CCKP43` sources at `/workspace/research/STRC6/cckp43/src/CCKP43/`.

### 3.1 Pinned Mathlib Lemmas Used

| Declaration | Exact File & Line (`Mathlib/...`) | Role in `LD3` |
|---|---|---|
| `SimpleGraph.tutte` | `Combinatorics/SimpleGraph/Tutte.lean:319` | Core 1-factor characterization `(∃ M : Subgraph G, M.IsPerfectMatching) ↔ ∀ u, ¬ G.IsTutteViolator u` |
| `SimpleGraph.IsTutteViolator` | `Combinatorics/SimpleGraph/Tutte.lean:36` | `u.ncard < ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard` |
| `SimpleGraph.Subgraph.IsMatching` | `Combinatorics/SimpleGraph/Matching.lean:67` | Subgraph matching predicate `∀ ⦃v⦄, v ∈ M.verts → ∃! w, M.Adj v w` |
| `SimpleGraph.Subgraph.IsPerfectMatching` | `Combinatorics/SimpleGraph/Matching.lean:236` | `M.IsMatching ∧ M.IsSpanning` |
| `SimpleGraph.Subgraph.isPerfectMatching_iff` | `Combinatorics/SimpleGraph/Matching.lean:254` | `M.IsPerfectMatching ↔ ∀ v, ∃! w, M.Adj v w` |
| `SimpleGraph.Subgraph.IsMatching.even_card` | `Combinatorics/SimpleGraph/Matching.lean:247` | `Even M.verts.toFinset.card` |
| `SimpleGraph.Subgraph.IsPerfectMatching.even_card` | `Combinatorics/SimpleGraph/Matching.lean:265` | `Even (Fintype.card V)` |
| `SimpleGraph.ConnectedComponent.even_card_of_isPerfectMatching` | `Combinatorics/SimpleGraph/Matching.lean:307` | Even component sizes when `H` has a 1-factor (`q = 0` case!) |
| `SimpleGraph.oddComponents` | `Combinatorics/SimpleGraph/Connectivity/Finite.lean:87` | `{c : G.ConnectedComponent \| Odd c.supp.ncard}` |
| `SimpleGraph.odd_ncard_oddComponents` | `Combinatorics/SimpleGraph/Connectivity/Finite.lean:104` | `Odd G.oddComponents.ncard ↔ Odd (Nat.card V)` (`q = 1` & parity!) |
| `SimpleGraph.ConnectedComponent` / `.supp` / `.mem_supp_iff` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:390,548,568` | Component decomposition of `delGraph H U` |
| `SimpleGraph.ConnectedComponent.toSimpleGraph` / `_adj` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:643,653` | Induced simple graph on component `C` (used in `KST` & `CaseU4`) |
| `SimpleGraph.Iso.connectedComponentEquiv` / `.isoEquivSupp` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:518,587` | Transport `oddComponents.ncard` across `delGraph_apexJoin_iso` |
| `SimpleGraph.pairwise_disjoint_supp_connectedComponent` / `iUnion_connectedComponentSupp` | `Combinatorics/SimpleGraph/Connectivity/Connected.lean:722,731` | Partition of vertices into connected components (`Prop. 3.1`) |
| `SimpleGraph.Subgraph.deleteVerts` / `_verts` / `_adj` | `Combinatorics/SimpleGraph/Subgraph.lean:1286,1293,1296` | Definitional match to `IsTutteViolator` (`delGraph H U`) |
| `SimpleGraph.edgeFinset` / `card_edgeFinset_le_card_choose_two` | `Combinatorics/SimpleGraph/Finite.lean:58,144` | `Finset` edge counts & `m ≤ C(n, 2)` for `t ∈ {0, 1, 2}` |
| `SimpleGraph.neighborFinset` / `card_neighborFinset_eq_degree` | `Combinatorics/SimpleGraph/Finite.lean:168,244` | Neighborhood `Finset`s and degree equality |
| `SimpleGraph.degree_le_of_le` | `Combinatorics/SimpleGraph/Finite.lean:346` | `H ≤ G → H.degree v ≤ G.degree v` |
| `SimpleGraph.maxDegree` / `degree_le_maxDegree` / `maxDegree_le_of_forall_degree_le` / `exists_maximal_degree_vertex` | `Combinatorics/SimpleGraph/Finite.lean:473,483,495,478` | Final theorem statement & `Sanity.lean` exact `maxDegree = Δ` |
| `SimpleGraph.sum_degrees_eq_twice_card_edges` | `Combinatorics/SimpleGraph/DegreeSum.lean:102` | Handshake lemma in `KST`, `CaseU4`, `CaseU5` |
| `SimpleGraph.induce_adj` | `Combinatorics/SimpleGraph/Maps.lean:230` | `(G.induce s).Adj u v ↔ G.Adj u v` |
| `SimpleGraph.Walk.IsCycle` / `IsCycle.map` / `IsCycle.mapLe` | `Combinatorics/SimpleGraph/Paths.lean:84,1052,1086` | `C_6`-freeness inheritance to subgraphs and induced subgraphs |
| `SimpleGraph.lineGraph` / `SimpleGraph.edist` | `Combinatorics/SimpleGraph/LineGraph.lean:34`, `Metric.lean:55` | Pure-Mathlib strong-clique hypothesis in `Main.lean` |
| `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow` | `Combinatorics/Enumerative/DoubleCounting.lean:87` | KST double counting in `KST.lean` (`Lemma 5.1`) |
| `Finset.powersetCard` / `mem_powersetCard` / `card_powersetCard` | `Data/Finset/Powerset.lean:198,202,212` | `3`-element vertex subsets in `KST.lean` |
| `Finset.card_union_add_card_inter` / `one_lt_card` / `two_lt_card` / `exists_subset_card_eq` | `Data/Finset/Card.lean:558,734,814,664` | Triple-intersection bound & distinct-vertex extraction |
| `Finset.exists_min_image` | `Data/Finset/Max.lean:534` | Min-slack center `c ∈ B` & two smallest `f`-neighbors `a, b ∈ N` in `CaseU5_Algebra.lean` |
| `Nat.choose_succ_succ'` / `Nat.choose_le_choose` | `Data/Nat/Choose/Basic.lean:66,351` | Tangent-line induction & monotonicity in `KST.lean` |
| `Fintype.card_sum` | `Data/Fintype/Sum.lean:63` | `Fintype.card (V ⊕ Fin m) = Fintype.card V + m` in `TutteBerge.lean` |
| `Set.ncard_coe_finset` | `Data/Set/Card.lean:667` | Bridge `Finset.card` ↔ `Set.ncard` in `TutteBergeEasy` / `TutteBerge` |

### 3.2 Reused Verified `CCKP43` Declarations (PR #188, Read-Only)

| Declaration | Exact File & Line (`cckp43/src/CCKP43/...`) | Role in `LD3` |
|---|---|---|
| `CCKP43.StrongAdj` / `IsStrongCliqueSet` / `IsMatchingSet` | `Defs.lean:26,30,36` | Strong clique & matching set predicates |
| `CCKP43.strongAdj_iff_lineGraph_edist_le_two` | `Defs.lean:79` | Pure-Mathlib `lineGraph.edist ≤ 2` ↔ `IsStrongCliqueSet` in `Main.lean` & `Sanity.lean` |
| `CCKP43.isMatchingSet_of_subgraph_isMatching` / `exists_subgraph_isMatching_of_isMatchingSet` | `Defs.lean:116,144` | Bridge between `IsMatchingSet` and `Subgraph.IsMatching` in `Defs.lean` & `TutteBerge.lean` |
| `CCKP43.MVerts` | `Defs.lean:135` | Covered vertices of a matching (`card = 2 * M.card`) |
| `CCKP43.list_to_isCycle` | `Defs.lean:424` | 1-call `C_6` construction from 6-element `List V` in `CommonC6.lean` & `CaseU5_Accounting.lean` |
| `CCKP43.isCycle_exists_two_adj` | `Defs.lean:511` | `C_6`-freeness of `hairyK5Delta` in `Sanity.lean` |
| `CCKP43.cckp_lemma43_card_le` / `cckp_lemma43_mathlib` | `Claim46_Main.lean:654,669` | Step 1: `matchingNumber H ≤ 5` in `Defs.lean` |

---

## 4. Module-by-Module Specification (Exact Signatures, Imports, Proof Sketches)

All modules open `Classical` (except computable witness helpers in `Sanity.lean` placed before `open scoped Classical`, following `CCKP43/Sanity.lean:16-141`). No module uses `import Mathlib` or `import Mathlib.Tactic`.

### Module 1: `LD3/Defs.lean` (`~180–240` LOC)

- **Imports:** `CCKP43.Defs`, `CCKP43.Claim46_Main`, `Mathlib.Combinatorics.SimpleGraph.Finite`, `Mathlib.Combinatorics.SimpleGraph.DegreeSum`, `Mathlib.Combinatorics.SimpleGraph.Paths`.
- **Purpose:** Ambient spanning subgraph `edgeInducedGraph`, `IsC6Free` + monotonicity, `matchingNumber`, Step 1 (`matchingNumber_le_five`), and `IsMatchingSet` ↔ `Subgraph.IsPerfectMatching` cardinality bridge.

```lean
namespace LD3
open scoped Classical
open SimpleGraph CCKP43

/-- `C₆`-freeness in pure Mathlib `Walk.IsCycle` terms. -/
def IsC6Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6

lemma isC6Free_of_le {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (hG : IsC6Free G) :
    IsC6Free H
-- Proof: `rintro ⟨u, p, hp, hlen⟩; exact hG ⟨u, p.mapLe hle, hp.mapLe hle, by simpa using hlen⟩` (Paths.lean:1086).

lemma isC6Free_of_embedding {V W : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
    (f : F ↪g G) (hG : IsC6Free G) : IsC6Free F
-- Proof: map `p` via `f.toHom`, `hp.map f.injective` (Paths.lean:1052).

/-- Ambient spanning subgraph `H = (V, S)` of a strong clique `S ⊆ E(G)` (Finding F7). -/
def edgeInducedGraph {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, e ∈ G.edgeSet) : SimpleGraph V where
  Adj u v := s(u, v) ∈ S
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h => G.loopless u (G.mem_edgeSet.mp (hS _ h))⟩

lemma edgeInducedGraph_le {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V))
    (hS : ∀ e ∈ S, e ∈ G.edgeSet) : edgeInducedGraph G S hS ≤ G

lemma edgeInducedGraph_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, e ∈ G.edgeSet) :
    (edgeInducedGraph G S hS).edgeFinset = S

lemma edgeInducedGraph_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset (Sym2 V)) (hS : ∀ e ∈ S, e ∈ G.edgeSet) (v : V) :
    (edgeInducedGraph G S hS).degree v ≤ G.degree v

/-- Matching number `μ(H)` of a finite simple graph `H`. -/
noncomputable def matchingNumber {V : Type*} [Fintype V] (H : SimpleGraph V) : ℕ :=
  (H.edgeFinset.powerset.filter (IsMatchingSet H)).sup Finset.card

lemma card_le_matchingNumber {V : Type*} [Fintype V] {H : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) :
    M.card ≤ matchingNumber H

lemma exists_max_matching {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), IsMatchingSet H M ∧ M.card = matchingNumber H
-- Proof: `∅` satisfies `IsMatchingSet H ∅`, so the filtered powerset is nonempty; apply `Finset.exists_mem_eq_sup`.

lemma card_MVerts_eq_two_mul {V : Type*} {H : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMatchingSet H M) : (MVerts M).card = 2 * M.card
-- Proof: `Finset.card_biUnion` on pairwise disjoint 2-element `e.toFinset` (`Sym2.card_toFinset_of_not_isDiag`).

lemma two_mul_matchingNumber_le_card {V : Type*} [Fintype V] (H : SimpleGraph V) :
    2 * matchingNumber H ≤ Fintype.card V

/-- Bridge between `IsPerfectMatching` and `matchingNumber`: `H` has a 1-factor iff `2 * μ(H) = |V|`. -/
lemma exists_isPerfectMatching_iff_two_mul_matchingNumber {V : Type*} [Fintype V]
    (H : SimpleGraph V) :
    (∃ M : H.Subgraph, M.IsPerfectMatching) ↔ 2 * matchingNumber H = Fintype.card V
-- (→): extract `M_set := H.edgeFinset.filter (· ∈ M.edgeSet)` via `isMatchingSet_of_subgraph_isMatching`,
--      show `MVerts M_set = Finset.univ` (from `M.IsSpanning`), so `2 * M_set.card = Fintype.card V`.
-- (←): take max matching `M` with `2 * M.card = Fintype.card V`, so `(MVerts M).card = Fintype.card V`,
--      hence `MVerts M = Finset.univ`, and `exists_subgraph_isMatching_of_isMatchingSet` gives `M'.IsPerfectMatching`.

/-- **Step 1 (`PROOF_1A.md` Lemma 2.1):** via verified `CCKP43.cckp_lemma43_card_le` at `k = 3`. -/
theorem matchingNumber_le_five {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hC6 : IsC6Free G) (S : Finset (Sym2 V)) (hS : IsStrongCliqueSet G S) :
    matchingNumber (edgeInducedGraph G S hS.1) ≤ 5
end LD3
```

---

### Module 2: `LD3/TutteBergeEasy.lean` (`~240–320` LOC)

- **Imports:** `LD3.Defs`, `Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite`, `Mathlib.Combinatorics.SimpleGraph.Subgraph`, `Mathlib.Combinatorics.SimpleGraph.Tutte`, `Mathlib.Data.Set.Card`.
- **Purpose:** Deleted-vertex graph `delGraph H U`, component partition identity (Prop. 3.1), easy Tutte–Berge upper bound (Lemma 3.2), and component edge-count sum identity (shared by `KST.lean` and `CaseU4.lean`).

```lean
namespace LD3
open scoped Classical
open SimpleGraph CCKP43

/-- `H - U` defined identically to Mathlib's `SimpleGraph.IsTutteViolator` (`Tutte.lean:37`). -/
abbrev delGraph {V : Type*} (H : SimpleGraph V) (U : Finset V) :
    SimpleGraph ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts :=
  ((⊤ : H.Subgraph).deleteVerts (U : Set V)).coe

/-- `∑_{C ∈ comp(H - U)} ⌊|V(C)| / 2⌋` (using `c.supp.ncard` directly to match `oddComponents`
    in `Connectivity/Finite.lean:87` and avoid `SetLike` `Fintype` double-coercion issues). -/
noncomputable def compHalfSum {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) : ℕ :=
  ∑ c : (delGraph H U).ConnectedComponent, c.supp.ncard / 2

/-- Number of odd connected components `o(H - U)`. -/
noncomputable def oddCompCard {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) : ℕ :=
  (delGraph H U).oddComponents.ncard

lemma delGraph_card_verts {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) :
    Fintype.card ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts + U.card = Fintype.card V

/-- **Proposition 3.1 (`PROOF_1A.md`):** `|V| = |U| + 2 * ∑ t_C + o(H - U)`. -/
theorem card_verts_eq_tutteBerge_decomp {V : Type*} [Fintype V] (H : SimpleGraph V)
    (U : Finset V) :
    Fintype.card V = U.card + 2 * compHalfSum H U + oddCompCard H U
-- Proof: partition `delGraph` verts into `c.supp` via `pairwise_disjoint_supp_connectedComponent` &
-- `iUnion_connectedComponentSupp` (Connected.lean:722,731), and apply `n = 2*(n/2) + (if Odd n then 1 else 0)`.

lemma oddCompCard_mod_two_of_even {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V)
    (heven : Even (Fintype.card V)) :
    oddCompCard H U % 2 = U.card % 2

/-- **Lemma 3.2 (`PROOF_1A.md`):** Easy Tutte–Berge upper bound for every matching `M` and `U ⊆ V`. -/
theorem matching_card_le_tutteBerge {V : Type*} [Fintype V] {H : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsMatchingSet H M) (U : Finset V) :
    M.card ≤ U.card + compHalfSum H U
-- Proof: split `M` into `M_U := M.filter (∃ u ∈ U, u ∈ ·)` and per-component `M_C` (edges with both
-- ends in `c.supp`). Inject `M_U ↪ U` via a chosen endpoint in `U` (`|M_U| ≤ |U|`); for each `C`,
-- `2 * M_C.card = (MVerts M_C).card ≤ Fintype.card c.supp`, so `M_C.card ≤ Fintype.card c.supp / 2`.

theorem matchingNumber_le_tutteBerge {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) :
    matchingNumber H ≤ U.card + compHalfSum H U ∧
    2 * matchingNumber H + oddCompCard H U ≤ Fintype.card V + U.card

/-- Component edge sum identity (used in `KST.lean` and `CaseU4.lean`). -/
theorem card_edgeFinset_delGraph_eq_sum_components {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) :
    (delGraph H U).edgeFinset.card =
      ∑ c : (delGraph H U).ConnectedComponent, c.toSimpleGraph.edgeFinset.card
-- Proof: every edge `s(x, y)` of `delGraph H U` has `x, y` in the same `ConnectedComponent`
-- (`ConnectedComponent.mem_supp_congr_adj`, Connected.lean:572), partitioning `(delGraph H U).edgeFinset`.
end LD3
```

---

### Module 3: `LD3/TutteBerge.lean` (`~280–360` LOC)

- **Imports:** `LD3.TutteBergeEasy`, `Mathlib.Combinatorics.SimpleGraph.Tutte`, `Mathlib.Data.Fintype.Sum`.
- **Purpose:** Self-contained derivation of the Tutte–Berge formula from Mathlib's `SimpleGraph.tutte` via the Finding F2 $(q - 2)$-apex reduction (`PROOF_1A.md` §3.2).

```lean
namespace LD3
open scoped Classical
open SimpleGraph CCKP43

/-- Universal apex join `H ∨ K_m` on `V ⊕ Fin m`. -/
def apexJoin {V : Type*} (H : SimpleGraph V) (m : ℕ) : SimpleGraph (V ⊕ Fin m) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => H.Adj u v
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr a, Sum.inr b => a ≠ b
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all [H.symm, ne_comm]⟩
  loopless := ⟨fun x h => by cases x <;> simp_all [H.loopless]⟩

lemma apexJoin_no_perfectMatching {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hq : 2 ≤ Fintype.card V - 2 * matchingNumber H) :
    ¬ ∃ M : (apexJoin H (Fintype.card V - 2 * matchingNumber H - 2)).Subgraph, M.IsPerfectMatching
-- Proof: given a 1-factor `M`, count vertices `v : V` matched to `Sum.inr _` (injection into `Fin (q-2)`,
-- at most `q - 2` such vertices). Remaining `≥ |V| - (q - 2) = 2μ(H) + 2` vertices of `V` are matched
-- pairwise inside `V`, giving a matching `M_V` of `H` with `2 * M_V.card ≥ 2 * μ(H) + 2`, contradiction!

lemma tutteViolator_apexJoin_apices_subset {V : Type*} [Fintype V] (H : SimpleGraph V) (m : ℕ)
    (heven : Even (Fintype.card (V ⊕ Fin m))) {S' : Set (V ⊕ Fin m)}
    (hviol : (apexJoin H m).IsTutteViolator S') :
    ∀ a : Fin m, Sum.inr a ∈ S'
-- Proof: `S'.toFinset` gives `oddCompCard > S'.ncard` and same parity (`oddCompCard_mod_two_of_even`),
-- hence `oddCompCard ≥ S'.ncard + 2 ≥ 2`. If `Sum.inr a ∉ S'`, then `Sum.inr a` is adjacent in the
-- remaining graph to every other surviving vertex, so `ConnectedComponent` is `Subsingleton`, forcing
-- `oddComponents.ncard ≤ 1`, contradiction!

/-- Graph isomorphism `((apexJoin H m) - S') ≃g (H - U)` when every apex lies in `S'`. -/
noncomputable def delGraph_apexJoin_iso {V : Type*} [Fintype V] (H : SimpleGraph V) (m : ℕ)
    (S' : Finset (V ⊕ Fin m)) (hapices : ∀ a : Fin m, Sum.inr a ∈ S') :
    delGraph (apexJoin H m) S' ≃g delGraph H (Finset.univ.filter fun v : V => Sum.inl v ∈ S')

lemma oddCompCard_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) :
    G₁.oddComponents.ncard = G₂.oddComponents.ncard
-- Proof: `φ.connectedComponentEquiv` (Connected.lean:518) + `ConnectedComponent.isoEquivSupp` (587)
-- preserves `Odd c.supp.ncard`.

/-- **Theorem 3.3 (`PROOF_1A.md`):** Tutte–Berge formula for every finite simple graph `H`. -/
theorem tutte_berge_exists {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∃ U : Finset V,
      U.card + compHalfSum H U = matchingNumber H ∧
      2 * matchingNumber H + oddCompCard H U = Fintype.card V + U.card
-- Proof: let `q := Fintype.card V - 2 * matchingNumber H`.
-- - `q = 0`: `H` has a 1-factor (`exists_isPerfectMatching_iff_two_mul_matchingNumber`), so every
--   component has even card (`ConnectedComponent.even_card_of_isPerfectMatching`, Matching.lean:307),
--   giving `oddCompCard H ∅ = 0`; take `U = ∅`.
-- - `q = 1`: `Odd (Fintype.card V)` implies `Odd (oddCompCard H ∅)` (`odd_ncard_oddComponents`,
--   Connectivity/Finite.lean:104), so `1 ≤ oddCompCard H ∅`; combined with `matchingNumber_le_tutteBerge`,
--   `oddCompCard H ∅ = 1`; take `U = ∅`.
-- - `2 ≤ q`: `H' := apexJoin H (q - 2)` has even order (`Fintype.card_sum`, Sum.lean:63) and no 1-factor
--   (`apexJoin_no_perfectMatching`). `SimpleGraph.tutte` (`Tutte.lean:319`) gives `S'` violating Tutte;
--   `tutteViolator_apexJoin_apices_subset` forces all `q - 2` apices into `S'`; `delGraph_apexJoin_iso` +
--   `oddCompCard_congr_iso` yields `oddCompCard H U ≥ U.card + q`, matching `matchingNumber_le_tutteBerge`!
end LD3
```

---

### Module 4: `LD3/CommonC6.lean` (`~220–280` LOC)

- **Imports:** `LD3.Defs`, `LD3.TutteBergeEasy`, `Mathlib.Data.Finset.Card`.
- **Purpose:** Shared `C₆` builders (`K33_contains_C6`, `P3_weak_C6`), Step 5 on arbitrary `H`-independent `I₀` (Finding F5), triple-intersection bound, and edge-partition identities on `U`.

```lean
namespace LD3
open scoped Classical
open SimpleGraph CCKP43

/-- **Lemma 4.1 (`PROOF_1A.md`):** Disjoint `X, Y` of size ≥ 3 with all `X × Y` edges force `C₆`. -/
theorem K33_contains_C6 {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
    (hdisj : Disjoint X Y) (hX : 3 ≤ X.card) (hY : 3 ≤ Y.card)
    (hcomplete : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ¬ IsC6Free G
-- Proof: `Finset.two_lt_card` (Card.lean:814) picks `x₁, x₂, x₃ ∈ X` and `y₁, y₂, y₃ ∈ Y`;
-- call `CCKP43.list_to_isCycle [x₁, y₁, x₂, y₂, x₃, y₃]` (CCKP43/Defs.lean:424).

/-- **Lemma 4.2 (`PROOF_1A.md`):** Weak `P₃` closure to `C₆` (`P3_weak_C6`). -/
theorem P3_weak_C6 {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {a b c : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : 1 ≤ ((G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) \ U).card)
    (h2 : 2 ≤ ((G.neighborFinset c ∩ G.neighborFinset b) \ U).card)
    (h3 : 3 ≤ ((G.neighborFinset c ∩ G.neighborFinset a) \ U).card) :
    ¬ IsC6Free G
-- Proof: pick `x₁`, then `x₂ ∈ (Sc ∩ Sb) \ {x₁}`, then `x₃ ∈ (Sc ∩ Sa) \ {x₁, x₂}`;
-- call `CCKP43.list_to_isCycle [a, x₁, b, x₂, c, x₃]`.

/-- **Lemma 4.3 (`PROOF_1A.md`, Finding F5):** Step 5 parameterized over ANY `H`-independent `I₀` disjoint from `U`. -/
theorem step5_bipartite_C6_common_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    let H := edgeInducedGraph G S hS.1
    let Nu := H.neighborFinset u ∩ I₀
    let Nv := H.neighborFinset v ∩ I₀
    let Su := G.neighborFinset u ∩ I₀
    let Sv := G.neighborFinset v ∩ I₀
    ((Nu \ Sv).card ≤ 1 ∨ (Nv \ Su).card ≤ 1) ∧
    min Nu.card Nv.card ≤ (Su ∩ Sv).card + 1
-- Note: `I₀` being `H`-independent is not even needed inside Step 5's proof (only `Disjoint U I₀`,
-- `StrongAdj` on `s(u, a), s(v, b) ∈ S`, and `CCKP43.list_to_isCycle [u, a₁, b₁, v, b₂, a₂]`)!

/-- **Proposition 4.4 (`PROOF_1A.md`):** Inclusion-exclusion triple-intersection bound. -/
lemma card_inter_tri_bound {V : Type*} (Sa Sb Sc : Finset V) :
    (Sc ∩ Sa).card + (Sc ∩ Sb).card ≤ Sc.card + (Sa ∩ Sb ∩ Sc).card
-- Proof: `Finset.card_union_add_card_inter` (Card.lean:558) on `Sc ∩ Sa` and `Sc ∩ Sb`.

/-- Exact edge-splitting identity for any `U : Finset V` (used in `KST`, `CaseU4`, and `CaseU5`). -/
theorem card_edgeFinset_add_induce_eq {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) :
    H.edgeFinset.card + (H.induce (U : Set V)).edgeFinset.card =
      (∑ x ∈ U, H.degree x) + (delGraph H U).edgeFinset.card
-- Proof: partition `H.edgeFinset` into `E_UU` (2 ends in `U`), `E_UI` (1 end in `U`), `E_II` (0 ends in `U`).
-- Show `∑ x ∈ U, H.degree x = 2 * |E_UU| + |E_UI|`, `|E_UU| = (H.induce U).edgeFinset.card`, and
-- `|E_II| = (delGraph H U).edgeFinset.card`.

lemma card_edgeFinset_le_sum_deg_add_del {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) :
    H.edgeFinset.card ≤ (∑ x ∈ U, H.degree x) + (delGraph H U).edgeFinset.card
end LD3
```

---

### Module 5: `LD3/KST.lean` (`~230–290` LOC)

- **Imports:** `LD3.CommonC6`, `LD3.TutteBergeEasy`, `Mathlib.Combinatorics.Enumerative.DoubleCounting`, `Mathlib.Data.Finset.Powerset`, `Mathlib.Data.Nat.Choose.Basic`.
- **Purpose:** KST double counting, tangent-line `ℕ`-inequalities, `hKST = (0, 3, 10, 17, 26, 36)`, superadditivity, and full refutation of `|U| ∈ {0, 1, 2, 3}` for `Δ ≥ 10` (`PROOF_1A.md` §5).

```lean
namespace LD3
open scoped Classical
open SimpleGraph CCKP43

/-- **Lemma 5.1 (`PROOF_1A.md`):** KST double-counting bound for `C₆`-free graphs. -/
theorem kst_choose3_bound {W : Type*} [Fintype W] (F : SimpleGraph W) (hC6 : IsC6Free F) :
    ∑ v : W, (F.degree v).choose 3 ≤ 2 * (Fintype.card W).choose 3
-- Proof: `Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow` (DoubleCounting.lean:87)
-- on `s := Finset.univ`, `t := Finset.powersetCard 3 Finset.univ`, `r v T := T ⊆ F.neighborFinset v`.
-- Every `T` of size 3 has `≤ 2` common neighbors (else `K33_contains_C6`), since `F.loopless` makes
-- `T` and its common neighbors disjoint.

/-- **Proposition 5.2 (`PROOF_1A.md`):** Subtraction-free tangent-line bounds (replaces discrete Jensen!). -/
lemma ten_mul_le_choose_three_add (x : ℕ) : 10 * x ≤ x.choose 3 + 40
lemma fifteen_mul_le_choose_three_add (x : ℕ) : 15 * x ≤ x.choose 3 + 70
-- Proof: direct cases for `x ≤ 6` (resp. `x ≤ 7`), then `Nat.choose_succ_succ'` (Choose/Basic.lean:66)
-- + induction for larger `x` (~8 LOC each).

def hKST : ℕ → ℕ
  | 0 => 0 | 1 => 3 | 2 => 10 | 3 => 17 | 4 => 26 | _ => 36

/-- **Lemma 5.3 (`PROOF_1A.md`):** Exact KST edge bound for all `n ≤ 2 * t + 1` (`t ≤ 5`). -/
theorem c6free_card_edges_le_hKST {W : Type*} [Fintype W] (F : SimpleGraph W) (hC6 : IsC6Free F)
    {t : ℕ} (ht : t ≤ 5) (hcard : Fintype.card W ≤ 2 * t + 1) :
    F.edgeFinset.card ≤ hKST t
-- Proof: `interval_cases t`: for `t = 0, 1, 2` use `card_edgeFinset_le_card_choose_two` (Finite.lean:144);
-- for `t = 3, 4` sum `ten_mul_le_choose_three_add` with `sum_degrees_eq_twice_card_edges` (DegreeSum.lean:102)
-- + `kst_choose3_bound` + `Nat.choose_le_choose` (Choose/Basic.lean:351) + `omega`;
-- for `t = 5` sum `fifteen_mul_le_choose_three_add` + `omega`.

/-- **Lemma 5.4 (`PROOF_1A.md`):** Superadditivity of `hKST` on `a + b ≤ 5` and `|E(H - U)| ≤ hKST d`. -/
lemma hKST_superadditive {a b : ℕ} (hab : a + b ≤ 5) : hKST a + hKST b ≤ hKST (a + b)
lemma hKST_mono {a b : ℕ} (h : a ≤ b) : hKST a ≤ hKST b

theorem delGraph_edges_le_hKST {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    (U : Finset V) {d : ℕ} (hd5 : d ≤ 5)
    (hsum : compHalfSum (edgeInducedGraph G S hS.1) U ≤ d) :
    (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card ≤ hKST d

/-- **Theorem 5.5 (`PROOF_1A.md`):** Resolves all `|U| ∈ {0, 1, 2, 3}` for `Δ ≥ 10` (hence `Δ ≥ 11`). -/
theorem case_U_le_3 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 10 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card ≤ 3)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10
end LD3
```

---

### Module 6: `LD3/CaseU4.lean` (`~300–380` LOC)

- **Imports:** `LD3.CommonC6`, `LD3.TutteBergeEasy`.
- **Purpose:** Full resolution of `|U| = 4` for `Δ ≥ 11` (`PROOF_1A.md` §6), including Finding F5's explicit `k3_u4_accounting` (covering both `C₀ = ∅` and arbitrary `r_x^{C₀} ≥ 0`) and subtraction-free Subcases 4.1A & 4.1B.

```lean
namespace LD3
open scoped Classical
open SimpleGraph CCKP43

/-- Subcase 4.0 helper: `compHalfSum = 0` forces every component of `delGraph H U` to have
    cardinality `1`, hence `0` edges. -/
lemma delGraph_edges_zero_of_compHalfSum_zero {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) (h0 : compHalfSum H U = 0) :
    (delGraph H U).edgeFinset.card = 0

/-- Subcase 4.1 structure lemma: `compHalfSum = 1` extracts a unique nontrivial component `C₀`
    with `|C₀| ≤ 3`, `|E(C₀)| ≤ 3`, and `|E(H - U)| = |E(C₀)|`. -/
lemma exists_unique_comp_of_compHalfSum_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) (U : Finset V) (h1 : compHalfSum H U = 1) :
    ∃ (C₀ : Finset V),
      Disjoint U C₀ ∧ C₀.card ≤ 3 ∧
      (H.induce (C₀ : Set V)).edgeFinset.card ≤ 3 ∧
      (delGraph H U).edgeFinset.card = (H.induce (C₀ : Set V)).edgeFinset.card
-- Proof: `Finset.sum_eq_one_iff` on `compHalfSum H U = 1` yields unique `c₀` with `card c₀.supp / 2 = 1`
-- (so `card c₀.supp ∈ {2, 3}`) and all other `c` having `card c.supp ≤ 1` (`0` edges). Lift `c₀.supp`
-- back to `C₀ : Finset V` via `Subtype.val` and apply `card_edgeFinset_delGraph_eq_sum_components`.

/-- **Lemma 6.1 (`PROOF_1A.md`, Finding F5 `L32b` `k3_u4_accounting`):**
    Exact `r_x^{C₀}`-safe accounting in subtraction-free `ℕ` form. -/
theorem k3_u4_accounting {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 4) (hdisj : Disjoint U C₀) (hC₀_card : C₀.card ≤ 3)
    (hdel : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
            ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card) :
    let H := edgeInducedGraph G S hS.1
    let I₀ := (Finset.univ \ U) \ C₀
    let dx := fun x => (G.neighborFinset x ∩ U).card
    let cx := fun x => (G.neighborFinset x ∩ C₀).card
    let rxC₀ := fun x => ((G.neighborFinset x \ H.neighborFinset x) ∩ C₀).card
    let rxI₀ := fun x => ((G.neighborFinset x \ H.neighborFinset x) ∩ I₀).card
    let ex := fun x => (Δ - G.degree x) + rxC₀ x + rxI₀ x
    let eGU := (G.induce (U : Set V)).edgeFinset.card
    let eHU := (H.induce (U : Set V)).edgeFinset.card
    let m_ex := eGU - eHU
    let eC₀ := (H.induce (C₀ : Set V)).edgeFinset.card
    (∀ x ∈ U, cx x ≤ 3) ∧
    (∀ x ∈ U, (G.neighborFinset x ∩ I₀).card + dx x + cx x ≤ Δ) ∧
    (∀ x ∈ U, (H.neighborFinset x ∩ I₀).card + dx x + cx x + ex x = Δ + rxC₀ x) ∧
    eHU ≤ eGU ∧
    S.card + eGU + m_ex + (∑ x ∈ U, ex x) = 4 * Δ + eC₀

/-- **Lemma 6.2 (`PROOF_1A.md`):** Triple-intersection bound on `I₀` for `u₁, u₂, u₃ ∈ U`. -/
lemma u4_triple_inter_bound {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀)
    {g d_c : V → ℕ}
    (hN : ∀ x ∈ U, Δ ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card + g x)
    (hS_ub : ∀ x ∈ U, (G.neighborFinset x ∩ I₀).card + d_c x ≤ Δ)
    {u₁ u₂ u₃ : V} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₃ : u₃ ∈ U)
    (h13 : u₃ ≠ u₁) (h23 : u₃ ≠ u₂) (hn13 : ¬ G.Adj u₃ u₁) (hn23 : ¬ G.Adj u₃ u₂) :
    Δ + d_c u₃ ≤
      ((G.neighborFinset u₁ ∩ G.neighborFinset u₂ ∩ G.neighborFinset u₃) ∩ I₀).card +
      max (g u₃) (g u₁) + max (g u₃) (g u₂) + 2

/-- **Theorem 6.3 (`PROOF_1A.md`):** Full refutation of `|U| = 4` for all `Δ ≥ 11`. -/
theorem case_U_eq_4 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 11 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 4)
    (hTB : compHalfSum (edgeInducedGraph G S hS.1) U ≤ 1) :
    S.card ≤ 5 * Δ - 10
-- Proof: split `compHalfSum = 0` (Subcase 4.0: `≤ 4*Δ ≤ 5*Δ - 10`) vs `compHalfSum = 1`.
-- In Subcase 4.1, `k3_u4_accounting` gives `eGU + e ≤ 1`:
-- - `eGU = 0, e ≤ 1`: pick 3 distinct `u₁, u₂, u₃ ∈ U` with `e = 0`, sort `c`, `u4_triple_inter_bound` + `K33_contains_C6`.
-- - `eGU = 1, e = 0`: extract the unique edge `vw` of `G[U]`, pick `u₁, u₂ ∈ U \ {v, w}` and `u₃ := v`;
--   `max (1 + c u₃) (c u₁) + max (1 + c u₃) (c u₂) ≤ c u₃ + 6` closes via `omega` + `K33_contains_C6`!
end LD3
```

---

### Module 7: `LD3/CaseU5_Accounting.lean` (`~230–290` LOC)

- **Imports:** `LD3.CommonC6`, `LD3.TutteBergeEasy`.
- **Purpose:** Decoupled Step 4 vertex-cover accounting at `|U| = 5` (Finding F5 `L22`), Case 7A (`Δ(overline{G[U]}) ≤ 1` explicit 4-edge Hamiltonian path — zero Ore!), and the single-inequality `P3_weak_C6` trigger (`PROOF_1A.md` §7.1–7.2 & Lemma 7.3).

```lean
namespace LD3
open scoped Classical
open SimpleGraph CCKP43

/-- Complement degree of `x ∈ U` inside `U`: `dbar_G U x = |{y ∈ U | y ≠ x ∧ ¬ G.Adj x y}|`. -/
noncomputable def complDegIn {V : Type*} (G : SimpleGraph V) (U : Finset V) (x : V) : ℕ :=
  (U.filter fun y => y ≠ x ∧ ¬ G.Adj x y).card

lemma degIn_add_complDegIn {V : Type*} [Fintype V] (G : SimpleGraph V) {U : Finset V} {x : V}
    (hx : x ∈ U) :
    (G.neighborFinset x ∩ U).card + complDegIn G U x + 1 = U.card

/-- **Lemma 7.1 (`PROOF_1A.md`, decoupled Finding F5 `L22`):**
    Exact accounting for ANY `5`-vertex cover `U` of `H` (`delGraph H U` edgeless). -/
theorem step4_u5_accounting {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    (hdel0 : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card = 0) :
    let H := edgeInducedGraph G S hS.1
    let I := Finset.univ \ U
    let dx := fun x => (G.neighborFinset x ∩ U).card
    let rxI := fun x => ((G.neighborFinset x \ H.neighborFinset x) ∩ I).card
    let ex := fun x => (Δ - G.degree x) + rxI x
    let eGU := (G.induce (U : Set V)).edgeFinset.card
    let eHU := (H.induce (U : Set V)).edgeFinset.card
    let mG := 10 - eGU
    let m_ex := eGU - eHU
    eHU ≤ eGU ∧ eGU ≤ 10 ∧
    (∀ x ∈ U, (G.neighborFinset x ∩ I).card + dx x ≤ Δ) ∧
    (∀ x ∈ U, (H.neighborFinset x ∩ I).card + dx x + ex x = Δ) ∧
    S.card + 10 + m_ex + (∑ x ∈ U, ex x) = 5 * Δ + mG ∧
    2 * mG = ∑ x ∈ U, complDegIn G U x

/-- **Lemma 7.2 (`PROOF_1A.md`, Case 7A):** If `Δ(overline{G[U]}) ≤ 1` and `mG ≥ 1, e + 1 ≤ mG, Δ ≥ 6`,
    then `G` contains `C₆` via an explicit 4-edge Hamiltonian path (ZERO Ore's theorem!). -/
theorem case_U5_compl_maxdeg_le_one {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 6 ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    {ex : V → ℕ} {mG : ℕ}
    (hN : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ (Finset.univ \ U)).card +
                   (G.neighborFinset x ∩ U).card + ex x = Δ)
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (hmG_pos : 1 ≤ mG) (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    (hdbar : ∀ x ∈ U, complDegIn G U x ≤ 1) :
    False
-- Proof: `2 * mG ≤ 5 → mG ≤ 2 → e ≤ 1`. Extract non-edge `u, v ∈ U`; `U \ {u, v}` has 3 distinct vertices
-- `w₁, w₂, w₃`, all adjacent in `G` to both `u` and `v`. At most 1 pair among `{w₁, w₂, w₃}` is a non-edge
-- (else `complDegIn ≥ 2`), yielding a 3-vertex path `p₁ - p₂ - p₃` in `G`. Step 5 gives `|S_u ∩ S_v| ≥ 1`,
-- pick `z ∈ S_u ∩ S_v`, and close `CCKP43.list_to_isCycle [u, p₁, p₂, p₃, v, z]`.

/-- **Lemma 7.3 (`PROOF_1A.md`):** Single-inequality `P3_weak_C6` trigger for `Δ ≥ 7`. -/
theorem u5_p3weak_trigger {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} {ex : V → ℕ}
    (hS_ub : ∀ x ∈ U, (G.neighborFinset x ∩ (Finset.univ \ U)).card + (G.neighborFinset x ∩ U).card ≤ Δ)
    (hN : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ (Finset.univ \ U)).card +
                   (G.neighborFinset x ∩ U).card + ex x = Δ)
    {a b c : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hca : ¬ G.Adj c a) (hcb : ¬ G.Adj c b)
    (hdc : (G.neighborFinset c ∩ U).card ≤ 2)
    (hfab : (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b)
    (htrig : max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
             max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset b ∩ U).card + ex b) + 3 ≤
             Δ + (G.neighborFinset c ∩ U).card) :
    False
-- Proof: `step5_bipartite_C6_common_nbrs` on `(c, a)` and `(c, b)` + `card_inter_tri_bound` + `omega`
-- yields all 3 bounds of `P3_weak_C6`, contradicting `hC6`.
end LD3
```

---

### Module 8: `LD3/CaseU5_Algebra.lean` (`~260–340` LOC)

- **Imports:** `LD3.CaseU5_Accounting`, `Mathlib.Data.Finset.Max`.
- **Purpose:** Uniform, graph-enumeration-free algebraic refutation of `|U| = 5` for `Δ ≥ 11` (`PROOF_1A.md` §7.3: Lemma 7.4 + Theorem 7.5). **Zero `decide`, zero 34-graph case split, zero `K₄ ⊔ {4}` special case.**

```lean
namespace LD3
open scoped Classical
open SimpleGraph CCKP43

/-- Helper: extract the two smallest elements `a ≠ b` of a `Finset` of cardinality `≥ 2`. -/
lemma exists_two_min_image {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a ≤ f b ∧ ∀ x ∈ s, x ≠ a → x ≠ b → f b ≤ f x
-- Proof: `Finset.exists_min_image` (Max.lean:534) on `s`, then again on `s.erase a` (~18 LOC).

/-- **Lemma 7.4 (`PROOF_1A.md`):** Complement-neighborhood double-counting identity on `U` (`|U| = 5`). -/
theorem u5_compl_nbr_sum_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hc : c ∈ U) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    (∑ x ∈ N, ((G.neighborFinset x ∩ U).card + ex x)) + ex c + 1 ≤
      4 * N.card + (4 - N.card).choose 2
-- Proof: partition `E(overline{G[U]})` (or ordered non-edge pairs `(x, y)` in `U × U`) into
-- `E_c`, `E_in` (inside `N`), `E_cross` (`N × R`), `E_out` (inside `R = (U.erase c) \ N`, `|R| = 4 - |N|`).
-- Using `∑_{x ∈ N} complDegIn x + |E_out| = mG + |E_in| ≥ mG` avoids all subtraction!

/-- **Subcase 7B.1 (`|B| = 1`):** `M_a + M_b ≤ d_c + 8`. -/
lemma u5_subcase_B_card_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    {U : Finset V} (hU : U.card = 5) {ex : V → ℕ} {mG : ℕ}
    (hmG_sum : 2 * mG = ∑ x ∈ U, complDegIn G U x)
    (he_le : (∑ x ∈ U, ex x) + 1 ≤ mG)
    {c : V} (hc : c ∈ U) (hB1 : (U.filter fun x => 2 ≤ complDegIn G U x) = {c}) :
    let N := U.filter fun y => y ≠ c ∧ ¬ G.Adj c y
    ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧
      (G.neighborFinset a ∩ U).card + ex a ≤ (G.neighborFinset b ∩ U).card + ex b ∧
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset a ∩ U).card + ex a) +
      max ((G.neighborFinset c ∩ U).card + ex c) ((G.neighborFinset b ∩ U).card + ex b) ≤
      (G.neighborFinset c ∩ U).card + 8
-- Proof: `|N| ∈ {2, 3, 4}`; every `x ≠ c` has `complDegIn ≤ 1`, so `|E_in| = |E_cross| = 0`,
-- `2 * mG = 2 * |N| + ∑_{r ∈ R} complDegIn r ≤ 2 * |N| + (4 - |N|)`, giving `mG ≤ 3, 3, 4` for `|N| = 2, 3, 4`.
-- Pick `a, b ∈ N` via `exists_two_min_image`; `interval_cases N.card` + `omega` closes all 3 cases!

/-- **Subcase 7B.2 (`|B| ≥ 2`):** `e_c ≤ 1` and `M_a + M_b ≤ d_c + 8`. -/
lemma u5_subcase_B_card_ge_two {V : Type*} [Fintype V] (G : SimpleGraph V)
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
      (G.neighborFinset c ∩ U).card + 8
-- Proof: First prove `mG ≤ B.card.choose 2 + (5 - B.card)` (counting non-edges inside `B` vs hitting `U \ B`).
-- For `B.card ∈ {2, 3, 4, 5}`, `mG ≤ 2 * B.card`, so `B.card * ex c ≤ ∑_{v ∈ B} ex v ≤ mG - 1 < 2 * B.card`
-- forces `ex c ≤ 1`! Then pick `a, b ∈ N` via `exists_two_min_image`, apply `u5_compl_nbr_sum_bound`,
-- and `interval_cases N.card` (values `2, 3, 4`) + `omega` closes all 9 max branches!

/-- **Theorem 7.5 (`PROOF_1A.md`):** Full refutation of `|U| = 5` for all `Δ ≥ 11`. -/
theorem case_U_eq_5 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 11 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 5)
    (hTB : compHalfSum (edgeInducedGraph G S hS.1) U = 0) :
    S.card ≤ 5 * Δ - 10
end LD3
```

---

### Module 9: `LD3/Main.lean` (`~140–200` LOC)

- **Imports:** `LD3.TutteBerge`, `LD3.KST`, `LD3.CaseU4`, `LD3.CaseU5_Algebra`.
- **Purpose:** Assembles Steps 1–7 into the pure-Mathlib theorems `c6free_strongClique_le`, `c6free_strongClique_le_maxDegree`, and `c6free_strongClique_le_fin` (exact signatures given in Section 1 above), plus `#print axioms` checks.
- **Assembly proof (~35 LOC):**
  1. Convert `hC_edges, hC_strong` into `hS : IsStrongCliqueSet G C` via `CCKP43.strongAdj_iff_lineGraph_edist_le_two` (`CCKP43/Defs.lean:79`).
  2. Extract `hdeg' : ∀ v : V, G.degree v ≤ Δ` via `SimpleGraph.degree_le_maxDegree` (`Finite.lean:483`) and align the classical `DecidableRel` instance.
  3. Set `H := edgeInducedGraph G C hS.1`; obtain `hμ : matchingNumber H ≤ 5` from `matchingNumber_le_five`.
  4. Obtain `⟨U, hTB, _⟩ := tutte_berge_exists H`, giving `U.card + compHalfSum H U ≤ 5`.
  5. Branch via `by_cases h3 : U.card ≤ 3`:
     - `U.card ≤ 3`: `case_U_le_3 (by omega) hdeg' hC6 hS h3 hTB`;
     - `U.card = 4`: `case_U_eq_4 hΔ hdeg' hC6 hS rfl (by omega)`;
     - `U.card = 5`: `case_U_eq_5 hΔ hdeg' hC6 hS rfl (by omega)`.

---

### Module 10: `LD3/Sanity.lean` (`~220–280` LOC)

- **Imports:** `LD3.Main`, `Mathlib.Combinatorics.SimpleGraph.Finite`.
- **Purpose:** Anti-vacuity, sharpness, and non-triviality checks (`S1–S4`), ensuring zero vacuous hypotheses in `c6free_strongClique_le`, `c6free_strongClique_le_maxDegree`, `c6free_strongClique_le_fin`, and `tutte_berge_exists`:

```lean
namespace LD3
open SimpleGraph CCKP43

/-- **S1 (`hairyK5Delta_sharp`):** For EVERY `Δ ≥ 5`, hairy `K₅` on `Fin (5 * (Δ - 3))` has:
    - exact `maxDegree = Δ`,
    - `C₆`-freeness (via `CCKP43.isCycle_exists_two_adj`),
    - a pure-Mathlib strong clique `C` (`lineGraph.edist ≤ 2`) of size `5 * Δ - 10`;
    and for `Δ ≥ 11`, directly instantiates `c6free_strongClique_le_fin` to achieve equality! -/
def hairyK5Delta (Δ : ℕ) : SimpleGraph (Fin (5 * (Δ - 3)))
noncomputable def hairyK5DeltaEdges (Δ : ℕ) : Finset (Sym2 (Fin (5 * (Δ - 3))))

theorem hairyK5Delta_sharp (Δ : ℕ) (hΔ : 11 ≤ Δ) :
    (hairyK5Delta Δ).maxDegree = Δ ∧
    (¬ ∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta Δ).Walk u u), p.IsCycle ∧ p.length = 6) ∧
    (∀ e ∈ hairyK5DeltaEdges Δ, e ∈ (hairyK5Delta Δ).edgeSet) ∧
    (∀ (e₁ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₁ ∈ hairyK5DeltaEdges Δ)
       (e₂ : Sym2 (Fin (5 * (Δ - 3)))) (_ : e₂ ∈ hairyK5DeltaEdges Δ)
       (he₁ : e₁ ∈ (hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta Δ).edgeSet),
       (hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
    (hairyK5DeltaEdges Δ).card = 5 * Δ - 10 ∧
    (hairyK5DeltaEdges Δ).card ≤ 5 * (hairyK5Delta Δ).maxDegree - 10

/-- **S2 (`hairyK5Delta11_concrete`):** Concrete `Δ = 11` (`Fin 40`, `|C| = 45`) witness passing
    through `c6free_strongClique_le_maxDegree`. -/
theorem hairyK5Delta11_concrete :
    (hairyK5Delta 11).maxDegree = 11 ∧ (hairyK5DeltaEdges 11).card = 45

/-- **S3 (`empty_graph_nonvacuity`):** `Fin 0` check verifying `maxDegree = 0 ≤ 11` and `∅.card = 0 ≤ 45`. -/
theorem empty_graph_nonvacuity :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 11 ∧ (∅ : Finset (Sym2 (Fin 0))).card ≤ 5 * 11 - 10

/-- **S4 (`tutteBerge_sanity`):** Non-vacuity witness of `tutte_berge_exists` on `K_{1, 3}` (`Fin 4`,
    `μ = 1`, `q = 2`, testing the `q ≥ 2` apex-join path!) and `P_3` (`Fin 3`, `μ = 1`, `q = 1`). -/
theorem tutteBerge_sanity_star3 :
    ∃ U : Finset (Fin 4), U.card + compHalfSum (star3) U = 1
end LD3
```

---

## 5. Finite Case Checks: Why Algebraic Hand Proofs Beat Kernel `decide` Here

A central planning question from `BRIEF_LDPLAN.md` and Critique Finding **F6** is how to discharge the finite case checks (specifically the `|U| = 5` graphs and the `hKST` superadditivity / `|U| = 4` checks):

| Finite Check | Naive Kernel `decide` Size | Verdict on `decide` | Planned Discharge Method in `LD3` |
|---|---:|---|---|
| **`|U| = 5` graphs & slack vectors `(G[U], e)`** | **`205,184`** labeled tuples ($\sum_{m=1}^{10}\binom{10}{m}\binom{m+4}{5}$) | **REJECTED** (blows `-M 3000` heap / heartbeat limit — Finding F6) | **Uniform algebraic hand proof (`CaseU5_Algebra.lean`, ~300 LOC, ZERO `decide`):** `PROOF_1A.md §7.3` collapses ALL `33` non-empty 5-vertex graphs and ALL `205,184` tuples into two short lemmas (`|B| = 1` vs `|B| ≥ 2 → e_c ≤ 1`, then `interval_cases N.card` on `{2, 3, 4}` + `omega`). Faster to compile (`< 5 s`), `< 260 MB` RAM, and directly generalizes to larger `k`! |
| **`|U| = 4` Subcase 4.1B max-sum (`c₁, c₂, c₃ ∈ {0..3}`)** | `64` triples | Unnecessary | **1-line `omega`** (`max (1 + c₃) c₁ + max (1 + c₃) c₂ ≤ c₃ + 6`)! |
| **`hKST` superadditivity (`a + b ≤ 5`) & `|B| ∈ {2..5}` inequality** | `21` / `4` integer cases | Optional (`omega` / `interval_cases`) | **`interval_cases` + `omega`** (instant, 0 kernel reduction bloat, 3 LOC each). |
| **KST tangent lines (`10x ≤ C(x,3) + 40`, `15x ≤ C(x,3) + 70`)** | Infinite (`∀ x : ℕ`) | N/A | **6-line induction** via `Nat.choose_succ_succ'` (`x ≤ 6/7` by `interval_cases` + `decide`/`norm_num`, inductive step by `omega`). |
| **`Sanity.lean` small witnesses (`Fin 4` star, `Fin 0`)** | Tiny (`≤ 16` pairs) | Safe on `Fin 4` | Direct algebraic proof for general `hairyK5Delta Δ` (works for all `Δ ≥ 11`, zero `decide` needed!). |

**Summary:** The entire `LD3` formalization uses **ZERO large kernel `decide` calls** and **ZERO external SAT/LRAT certificates**, keeping compile time per module to `~3–10 s` and peak anonymous memory well below `350 MB`.

---

## 6. Risk Register and Mitigations

| ID | Risk | Severity | Exact Failure Mode | Concrete Mitigation Baked Into This Plan |
|---|---|---|---|---|
| **R1** | `DecidableRel G.Adj` vs `open scoped Classical` diamond on `G.maxDegree` / `G.degree` | **Medium** | `SimpleGraph.maxDegree` (`Finite.lean:473`) takes explicit `[DecidableRel G.Adj]`, while internal lemmas use `Classical.decRel`. Passing `G.degree` across modules with mismatched instances fails unification. | `Main.lean` converts `hdeg : G.maxDegree ≤ Δ` once at the top into `∀ v, (G.neighborFinset v).card ≤ Δ` under `open scoped Classical` (using `Finset.card_congr` / `Subsingleton.elim` on `Fintype`), and **all internal modules 1–8 stay strictly inside `open scoped Classical`**. |
| **R2** | `Tutte.lean` `Set.ncard` vs `Finset.card` & `deleteVerts` subtype coercions | **Medium** | `IsTutteViolator` (`Tutte.lean:37`) uses `Set.ncard` and `((⊤ : G.Subgraph).deleteVerts u).coe` (not `G.induce uᶜ`), causing friction when transporting across `apexJoin` or counting components. | **Define `delGraph H U` definitionally as `((⊤ : H.Subgraph).deleteVerts (U : Set V)).coe`** (`TutteBergeEasy.lean`), and prove `delGraph_apexJoin_iso` + `oddCompCard_congr_iso` once in `TutteBerge.lean` via `Iso.connectedComponentEquiv` (`Connected.lean:518`) and `ConnectedComponent.isoEquivSupp` (`Connected.lean:587`). |
| **R3** | `Nat` truncated subtraction hazards in Steps 4–6 | **Low–Med** | Writing `Δ - d_x - e_x` in `ℕ` silently saturates to `0` when `d_x + e_x > Δ`, breaking subtraction cancellation. | **Every single inequality in Modules 4–8 is written subtraction-free in `ℕ`** (e.g., `|N_x| + d_x + e_x = Δ`, `|S_x| + d_x ≤ Δ`, `min |N_u| |N_v| ≤ |S_u ∩ S_v| + 1`), verified in `PROOF_1A.md` §4–7. Zero `ℤ` casts needed! |
| **R4** | `ConnectedComponent.supp` `SetLike` coercion / `Fintype` instance synthesis | **Low–Med** | Mathlib's `Matching.lean:310` flags a Lean 4 discrimination-tree issue on `[SetLike X]` double coercions for `c.supp`. | Keep `open scoped Classical` active and write `Fintype.card c.supp` (or `c.supp.ncard` via `Set.ncard_eq_toFinset_card'`) explicitly with `letI : Fintype c.supp := Fintype.ofFinite _` where needed, matching `Matching.lean:339`. |
| **R5** | Module memory spike (`> 400 MB` anon RAM) | **Low** | Large monolithic files (`> 900` LOC) or `import Mathlib.Tactic` / heavy `grind` calls can push peak anonymous memory over `400 MB`. | **Every module is capped at `≤ 380` LOC** (10 modules), uses **targeted imports only** (zero `import Mathlib.Tactic`, zero `import Mathlib`), zero large `decide`, and compiles sequentially with `lean -j1 -M 3000 -s 65536` via `run_low_lean_candidate_v3.sh`. |
| **R6** | `CCKP43` `.olean` path availability during build | **Low** | `LD3/Defs.lean` imports `CCKP43.Defs` and `CCKP43.Claim46_Main`. If `/tmp/cckp43/CCKP43/*.olean` is absent (e.g. after a `/tmp` clean), `LD3` build needs `CCKP43` rebuilt first. | Build script checks `/tmp/cckp43/CCKP43/Claim46_Main.olean` first (rebuilding read-only `CCKP43` into `/tmp/cckp43` if missing) and passes `LEAN_PATH=/tmp/ld3:/tmp/cckp43:<formal-conjectures lake paths>`. |
| **R7** | `CaseU5_Algebra.lean` double-counting over unordered `Sym2` vs ordered `U × U` pairs | **Low** | Partitioning `Sym2 V` edges of `overline{G[U]}` into 4 sets can be verbose compared to summing `complDegIn` over ordered pairs `(x, y) ∈ U × U`. | Prove `u5_compl_nbr_sum_bound` directly via **ordered pairs** `{(x, y) ∈ U × U | x ≠ y ∧ ¬ G.Adj x y}`: `2 * mG = ∑_{x ∈ U} complDegIn x` splits cleanly into `c`, `N`, `R` (`Finset.sum_union`) in ~35 LOC! |

---

## 7. Build, Verification, and Anti-Vacuity Protocol (For Downstream Build & Verify Sessions)

1. **Sequential Build Order (`run_low_lean_candidate_v3.sh 600`, `lean -j1 -M 3000 -s 65536`):**
   Compile modules strictly in topological order `1 → 10` (`Defs`, `TutteBergeEasy`, `TutteBerge`, `CommonC6`, `KST`, `CaseU4`, `CaseU5_Accounting`, `CaseU5_Algebra`, `Main`, `Sanity`) into `/tmp/ld3/LD3/<Mod>.olean`, logging wall time and `peak_anon_shmem` per module (target `< 400 MB` each, `0` errors, `0` warnings).
2. **Static Hygiene Gate (Matching `CCKP43/BUILD_REPORT.md §2`):**
   - Zero matches across `/workspace/research/STRC6/ld3/src/LD3/*.lean` for:
     `\b(sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque|debug)\b|axiom |import Mathlib\.Tactic|import Mathlib$|#eval`
   - Zero `.olean` files inside `/workspace/research/STRC6/ld3/` (`find /workspace/research/STRC6/ld3 -name '*.olean'` empty).
3. **Axiom Audit Gate:**
   `#print axioms` on `LD3.c6free_strongClique_le`, `LD3.c6free_strongClique_le_maxDegree`, `LD3.c6free_strongClique_le_fin`, `LD3.tutte_berge_exists`, `LD3.hairyK5Delta_sharp` must report strictly a subset of `{propext, Classical.choice, Quot.sound}`.
4. **Fresh Independent Verification Gate (Neon Verify):**
   - Zero-reuse clean rebuild of both `CCKP43` (read-only) and `LD3` into a fresh `/tmp/ld3_verify/` directory;
   - Independent `AuditTypes.lean` verifying exact pure-Mathlib types of `c6free_strongClique_le`, `c6free_strongClique_le_maxDegree`, `c6free_strongClique_le_fin`, and `hairyK5Delta_sharp` (zero custom predicates in the three headline theorem statements);
   - Anti-vacuity checks `S1–S4` in `Sanity.lean` proving exact tightness at every `Δ ≥ 11` via `hairyK5Delta Δ`.

STATUS: READY (no GAP)
