# Lean 4 Formalization Plan (`STRC6/k4d13/PLAN_K4D13.md`): $C_8$-Free Strong Clique Bound $\omega'_2(G) \le 7(\Delta - 3)$ for $\Delta \ge 13$ (Package `K4D13`)

- **Date:** 2026-11-30 (PST)
- **Companion Proof:** [PROOF_K4D13.md](file:///workspace/research/STRC6/k4d13/PROOF_K4D13.md) (complete, line-by-line, **zero gaps**).
- **Target Theorems:**
  1. **Theorem 1 (Unconditional Bound for $\Delta \ge 13$):** `K4D13.c8free_strongClique_le_d13` (`13 ≤ Δ`, `G.maxDegree ≤ Δ`, $C_8$-free, strong clique $C \implies C.\mathrm{card} \le 7 \cdot (\Delta - 3)$), plus `_maxDegree_d13` and `_fin_d13` specializations.
  2. **Sharpness & Non-Vacuity:** `K4D13.hairyKDelta_attains_d13`, `K4D13.boundary_k4_d13` (`KGLow.hairyKDelta 4 13`: `70` edges, `maxDegree = 13`, $C_8$-free, strong clique), and `K4D13.empty_graph_nonvacuity_d13` (`Fin 0`).
  3. **Theorems 2 & 3 (Bonus Unconditional Stability & Exact Extremal Uniqueness):** `K4D13.c8free_strongClique_stability_d14` (`14 ≤ Δ`, `6 * Δ - 7 ≤ C.card`), `K4D13.c8free_strongClique_stability_d13_eq` (`Δ = 13`, `C.card = 70`), and `K4D13.c8free_strongClique_unique_d13` (`13 ≤ Δ`, `C.card = 7 * (Δ - 3) → H[V(C)] ≃g KGLow.hairyKDelta 4 Δ`, lowering PR #226's uniqueness threshold from $\Delta \ge 15$ to $\Delta \ge 13$).
- **Toolchain & Pinned Mathlib:** Lean 4 **`v4.33.1`** (`/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`), pinned Mathlib commit **`0df444a3`** (`/workspace/conjectures/formal-conjectures/.lake/packages/mathlib`), `LEAN_PATH` from `/tmp/mlp.txt`.
- **Target Package Location:** `/workspace/research/STRC6/k4d13/src/K4D13/` (all compiled `.olean`/`.ir`/`.setup.json` artifacts — including the read-only `KGen` and `KGLow` `.olean`s built from unmodified upstream sources — live strictly under `/tmp/K4D13/` and `/tmp/K4D13_AUDIT/`; **zero** build artifacts under `/workspace/research/STRC6/`, and **zero** edits to frozen `STRC6/kgen/` or `STRC6/kglow/`).
- **Result Nature:** **100% UNCONDITIONAL pure-Mathlib theorem** — axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`; **zero** `native_decide`, **zero** `decide` over graphs or large types, **zero** SAT/LRAT/TCB, **zero** `Mathlib.Tactic.*`.
- **Locked Memory & Hygiene Policy (`KGen`/`KGLow` Errata `E1`–`E8`):** Every module compiles sequentially via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` using Lean `v4.33.1` **`module` + `public import` + `--setup` JSON** (omitting `.olean.private`/`.olean.server`), strict `≤ 395`-LOC module cap, and **`max(VmHWM, ru_maxrss) ≤ 1,000 MiB` TOTAL `VmRSS`** measured from `/proc/<pid>/status` and isolated `fork()` `getrusage(RUSAGE_CHILDREN)`.

---

## 1. Exact Pure-Mathlib Headline Statements, Sharpness, Non-Vacuity, Stability & Uniqueness

All public signatures strictly follow `PLAN_KG_ERRATA.md` / `PLAN_KGL_ERRATA.md` **E1** (zero `open scoped Classical` in public headers; caller supplies `[DecidableRel G.Adj]`, and `[DecidableEq V]` ONLY on `c8free_strongClique_stability_*`) and **E5** (`SimpleGraph.fromEdgeSet (C : Set (Sym2 V))` in uniqueness; sharpness directly instantiates the headline theorem).

### 1.1 Unconditional Headline Bound & Variants (`K4D13/Main.lean`)

```lean
namespace K4D13

/-- **Theorem 1 (`k = 4, Δ ≥ 13`, Unconditional Pure Mathlib):**
    In any finite `C_8`-free simple graph `G` with `G.maxDegree ≤ Δ` and `13 ≤ Δ`,
    every strong clique `C` of `E(G)` (pairwise `G.lineGraph.edist ≤ 2`) satisfies
    `C.card ≤ 7 * (Δ - 3)`. -/
theorem c8free_strongClique_le_d13
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)

/-- **`Δ = G.maxDegree` Specialization (`k = 4, 13 ≤ G.maxDegree`, Unconditional):** -/
theorem c8free_strongClique_le_maxDegree_d13
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 13 ≤ G.maxDegree)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (G.maxDegree - 3)

/-- **`Fin N` Specialization (`V = Fin N`, `k = 4, 13 ≤ Δ`, Unconditional):** -/
theorem c8free_strongClique_le_fin_d13
    {N Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hΔ : 13 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)
```

*(Arithmetic sanity: for all `13 ≤ Δ`, `Δ - 3 ≥ 10` never underflows in `ℕ`, and `7 * (Δ - 3) = (2 * 4 - 1) * (Δ - 4 + 1)`. Universe-polymorphic `{V : Type*}` with zero `[DecidableEq V]` and zero `open scoped Classical`.)*

### 1.2 Sharpness at $\Delta = 13$ & Non-Vacuity (`K4D13/Sanity_HairyK.lean`)

Imports frozen `KGLow.Sanity_HairyK` directly (zero duplication of `hairyKDelta` or `hairyKDelta_sharp`!) and exports:

```lean
/-- **Anti-Vacuity & Exact Sharpness for ALL `13 ≤ Δ`:**
    Instantiates `K4D13.c8free_strongClique_le_maxDegree_d13` directly on `KGLow.hairyKDelta 4 Δ`. -/
theorem K4D13.hairyKDelta_attains_d13 (Δ : ℕ) (hΔ : 13 ≤ Δ) :
    (KGLow.hairyKDelta 4 Δ).edgeFinset.card = 7 * (Δ - 3) ∧
    (KGLow.hairyKDelta 4 Δ).maxDegree = Δ ∧
    (KGLow.hairyKDelta 4 Δ).edgeFinset.card ≤ 7 * ((KGLow.hairyKDelta 4 Δ).maxDegree - 3)

/-- **Concrete Boundary Witness at `k = 4, Δ = 13` (`70` edges on `56` vertices, `maxDegree = 13`):** -/
theorem K4D13.boundary_k4_d13 :
    (KGLow.hairyKDelta 4 13).edgeFinset.card = 70 ∧
    (KGLow.hairyKDelta 4 13).maxDegree = 13 ∧
    (KGLow.hairyKDelta 4 13).edgeFinset.card ≤ 7 * ((KGLow.hairyKDelta 4 13).maxDegree - 3)

/-- **Empty-Graph (`Fin 0`) Non-Vacuity Check:** instantiates `c8free_strongClique_le_fin_d13`. -/
theorem K4D13.empty_graph_nonvacuity_d13 (Δ : ℕ) (hΔ : 13 ≤ Δ) :
    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ ∧
    (∅ : Finset (Sym2 (Fin 0))).card ≤ 7 * (Δ - 3)
```

### 1.3 Unconditional Stability ($\Delta \ge 14$ Linear-Gap & $\Delta = 13$ Equality) & Exact Extremal Uniqueness ($\Delta \ge 13$) (`K4D13/StabilityUnique_D13.lean`)

```lean
/-- **Theorem 2(a) (Linear-Gap Stability for `14 ≤ Δ`, Unconditional):**
    Explicit `[DecidableEq V]` per `E1`; `6 * Δ - 7 = 7 * (Δ - 3) - (Δ - 13) + 1` (no `ℕ` underflow). -/
theorem K4D13.c8free_strongClique_stability_d14
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 14 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hbig : 6 * Δ - 7 ≤ C.card) :
    ∃ U : Finset V, U.card = 7 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - 6)

/-- **Theorem 2(b) (Exact-Equality Structural Stability at `Δ = 13`, Unconditional):** -/
theorem K4D13.c8free_strongClique_stability_d13_eq
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 13)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = 70) :
    ∃ U : Finset V, U.card = 7 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ 7)

/-- **Theorem 3 (Exact Extremal Uniqueness for ALL `13 ≤ Δ`, Unconditional Pure Mathlib):**
    Pure Mathlib `SimpleGraph.Iso` (`≃g`), ZERO `[DecidableEq V]` per `E1`/`E5`. -/
theorem K4D13.c8free_strongClique_unique_d13
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = 7 * (Δ - 3)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      KGLow.hairyKDelta 4 Δ)
```

---

## 2. Locked Memory Policy (`TOTAL VmRSS ≤ 1,000 MiB`), Measured Import Closures, and `KGen`/`KGLow` Errata Conventions

### 2.1 Ground-Truth Measured Import Closures on Pinned Mathlib `0df444a3`

Using read-only transitive-closure inspection (`kglow/tools/gen_setup.py` logic against `/tmp/mlp.txt`, `/workspace/research/STRC6/kgen/src`, and `/workspace/research/STRC6/kglow/src`, recorded in `/tmp/k4d13/exp4_measure_closures_and_ffam.py`), we measured the **exact** Mathlib `.olean + .ir` disk closure (omitting `.olean.private`/`.olean.server`) of every planned `K4D13` module and anchored every estimate to live cold-replay measurements from [VERIFY_KGL.md §2](file:///workspace/research/STRC6/kglow/VERIFY_KGL.md#L42-L105):

| Import Tier (`K4D13`) | Transitive Modules | Mathlib Disk (`.olean` + `.ir`) | Upstream `KGen` / `KGLow` | Live `VERIFY_KGL.md` Anchor (`PassMax`) | Projected `K4D13` `PassMax` (`≤ 260` LOC) |
|---|---:|---:|---:|---|---:|
| **Tier A (`Arith_D13`)**: `KGLow.Staircase_Arith` + `Init` ONLY *(ZERO Mathlib!)* | `632` | **`112.22 MiB`** (`94.74 + 17.49`) | `0 / 1` | `KGLow.Staircase_Arith`: **`322.4 MiB`** (`391` LOC) | **`240–330 MiB`** |
| **Tier B2 (`HamConn7`, `N9_P7Free`)**: `KGen.HamAvg`, `KGen.CCKP43M.Defs_B` (`+ KGLow.K4_PathFree`) | `2,707–2,709` | **`787.83 MiB`** (`500.72 + 287.10`) | `4 / 0–2` | `KGen.HamAvg`: **`806.6 MiB`**; `KGLow.K4_P7Free`: **`838.2 MiB`** | **`805–860 MiB`** |
| **Tier C1 (`Staircase_Realize_Low`)**: `KGLow.{Step5Bipartite_Sharp,No3T_Accounting,Staircase_Expand,Staircase_Realize}` | `2,730` | **`787.73 MiB`** (`500.64 + 287.09`) | `19 / 6` | `KGLow.Staircase_Realize`: **`897.5 MiB`** (`190` LOC) | **`860–910 MiB`** *(watch-item; F1 split ready at `950 MiB`)* |
| **Tier C2 (`Dense7_Core`, `Wall1_D13`, `Wall2_D13`, `Main`, `Sanity_HairyK`, `StabilityUnique_D13`)** | `2,728–2,765` | **`787.91 MiB`** (`500.80 + 287.11`) | `20–21 / 2–38` | `KGLow.K4_KST_N15`: **`828.0 MiB`**; `KGLow.LargeT_CPW`: **`849.3 MiB`**; `KGLow.Sanity_HairyK`: **`841.4 MiB`**; `KGLow.StabilityUnique`: **`830.1 MiB`** | **`810–900 MiB`** |

**Key quantitative takeaway:** Every single `K4D13` module sits on the exact same `112.22 MiB` (Tier A) or `787.73–787.91 MiB` (Tier B2/C) Mathlib closure already empirically proved to compile at `322–898 MiB` in `VERIFY_KGL.md`. With strict `≤ 260`-LOC sizing (`≤ 395` hard cap) and zero `Mathlib.Tactic.*`, all `10` modules project to **`240–910 MiB ≤ 1,000 MiB`**!

### 2.2 Binding `KGen`/`KGLow` Errata Conventions (`E1`–`E8`)

Every source file and build tool in `STRC6/k4d13/` MUST enforce:
1. **`E1` (Pure Headers & Scoped Classical):** Zero `open scoped Classical` in public headline modules (`Main.lean`, `Sanity_HairyK.lean`, `StabilityUnique_D13.lean`). Internal classical bridges (specifically `delGraph` component sums in `Wall1_D13.lean`) live strictly inside `section ClassicalBridge ... end ClassicalBridge`; `[DecidableEq V]` appears ONLY on `c8free_strongClique_stability_*`.
2. **`E2` / `E8` (Locked Memory Ceiling & Dual Telemetry):** Every module is compiled strictly sequentially via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` with:
   ```text
   /workspace/research/STRC6/run_low_lean_candidate_v3.sh 600 \
     /home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean \
     -j1 -M 1400 -s 65536 -DElab.async=false \
     --setup=/tmp/K4D13/setup/<Mod>.json \
     -R /workspace/research/STRC6/k4d13/src \
     -o /tmp/K4D13/olean/<ModPath>.olean <src>.lean
   ```
   Measure `VmHWM` via `/proc/<pid>/status` and `ru_maxrss` via isolated `os.fork()` `getrusage(RUSAGE_CHILDREN)` (never reading `/tmp/D6SAT/vmhwm.log` or touching `vmhwm_watch.py`). PASS requires **`PassMax = max(VmHWM, ru_maxrss) ≤ 1,000.0 MiB` TOTAL**. If over `1,000 MiB`, split (`F1`); never unilaterally assume a `2,000 MiB` exception — STOP with `"BLOCKED: memory <module> <numbers>"`.
3. **`E4` (Zero `Mathlib.Tactic.*` Imports & `Type 0` Transport):** Zero `Mathlib.Tactic.*` or bare `import Mathlib` anywhere in `STRC6/k4d13/src/`. All arithmetic uses `Init` `omega` / `grind` / `Int.mul_nonneg` (same pattern as `KGLow.Staircase_Arith`). Small-graph `HamAvg` lemmas transport `W` to `Fin 7` / `Fin 6` via `Fintype.equivFin` while public theorems remain universe-polymorphic (`{V : Type*}`).
4. **`E5` (LOC Cap & Anti-Vacuity):** Every `.lean` file has `≤ 395` LOC (planned max `~255` LOC). `K4D13.hairyKDelta_attains_d13` and `K4D13.boundary_k4_d13` directly instantiate `K4D13.c8free_strongClique_le_maxDegree_d13`.
5. **`E6` (Strict Upstream Read-Only Discipline):** Never edit `STRC6/kgen/` or `STRC6/kglow/`; never rely on `private` declarations from either package (in particular, `K4D13.N9_P7Free` does NOT rely on `KGLow.K4_PathFree`'s private `longest_path_cycle_splice` or `KGLow.K4_P7Free`'s private `pathToWalk`, instead using public `KGen.weighted_cycle_ham_avg` and public `KGen.CCKP43M.list_to_isCycle`!).
6. **`E7` (Progress & Upstream Verification):** Build the frozen `KGen` (`21` modules) and `KGLow` (`38` modules) `.olean`s directly from unmodified `/workspace/research/STRC6/{kgen,kglow}/src` into `/tmp/K4D13/{kgen_olean,kglow_olean}` with `-R /workspace/research/STRC6/kgen/src` and `-R /workspace/research/STRC6/kglow/src` and their own `--setup` JSONs; assert `21 / 21` `.olean` SHA-256 parity with `STRC6/kgen/OLEAN_HASHES_build.sha256` and `38 / 38` parity with `STRC6/kglow/OLEAN_HASHES_build.sha256`. Write build logs only to `STRC6/k4d13/BUILD_PROGRESS.md`.

---

## 3. Read-Only Upstream Closure (`KGen` + `KGLow`) and Versioned Port Diff Policy

### 3.1 Read-Only Prebuilt Upstream Closure (`21` `KGen` + `38` `KGLow` = `59` Modules, Zero Edits!)

Both `STRC6/kgen/` (`33/33` `HASHES.sha256` OK) and `STRC6/kglow/` (`40/40` `HASHES.sha256` OK) remain **100% read-only**. At build time (and in cold `replay.sh`), `tools/lean_build.py` compiles the exact `59` transitively imported upstream modules into separate `/tmp` directories (`/tmp/K4D13/kgen_olean` and `/tmp/K4D13/kglow_olean`; `/tmp/K4D13_AUDIT/...` for cold replay) and verifies bit-for-bit `.olean` hash parity before compiling `K4D13`:

| Frozen Upstream Group (Built Read-Only into `/tmp/K4D13/{kgen,kglow}_olean`) | Count | Verified Peak `PassMax` (`VERIFY_KGL.md`) | Exact Public Exports Used by `K4D13` |
|---|---:|---:|---|
| `KGen.CCKP43M.*` (`13`), `Defs`, `TutteBergeEasy`, `TutteBerge`, `UnifiedAccounting` (`4`), `CycleInterp_Perm`, `CycleInterp_Main`, `HamAvg` (`3`), `Step5Bipartite` (`1`) | `21` | `849.4 MiB` | `IsC2kFree`, `IsStrongCliqueSet`, `strongAdj_iff_lineGraph_edist_le_two`, `list_to_isCycle`, `tutte_berge_exists_strongClique`, `delGraph`, `compHalfSum`, `card_edgeFinset_delGraph_eq_sum_components`, `card_filter_avoid_U_le`, `card_edgeFinset_le_of_decomp`, `weighted_cycle_ham_avg`, `sum_erase_adj`, `complete_bipartite_isCycle_two_mul` |
| `KGLow.Woodall_*` (`15`), `CliquePaddedWoodall{_Core,}` (`2`), `LargeT_CPW` (`1`) | `18` | `923.9 MiB` | `woodall_thm4_c2kfree`, `WoodallThm4Prop`, `hCPW`, `card_edges_le_hCPW_component` |
| `KGLow.K4_{PathSplit,PathFree,P7Free,KST_N15}` (`4`), `Main_Parametric`, `Main` (`2`) | `6` | `840.0 MiB` | `IsSimplePathList`, `two_mul_card_edges_le_of_no_path`, `card_filter_mem_edgeFinset_eq_degree` |
| `KGLow.Step5Bipartite_Sharp`, `No3T_{Compl,Accounting}`, `Staircase_{Arith,Expand,Realize,Ham,Case2Lower,Case2a,Case2b,Case2,Refute}` | `12` | `897.5 MiB` | `common_neighbors_ge_of_nonadj_sharp`, `extGNbrs`, `degInU`, `slackE`, `scoreF`, `complEdges`, `card_extNbrs_add_scoreF_eq`, `card_edgeFinset_add_inducedEdges_le_delGraph`, `no3T_master_ineq`, `no3T_subset_compl_bound`, `baseZ`, `betaStarZ`, `lowerZ`, `stability_shift_ge`, `sortRel`, `IsStaircaseValid`, `c2k_of_simpleCycle_2k_list`, `exists_simpleCycle_2k_of_strict_avg`, `prefix_partition` |
| `KGLow.Sanity_HairyK`, `KGLow.StabilityUnique_Iso` *(Note: `KGLow.Stability_Parametric` and `KGLow.StabilityUnique` are NOT imported!)* | `2` | `841.4 MiB` | `hairyKDelta`, `instDecidableRelHairyKDelta`, `hairyKDelta_sharp`, `iso_hairyKDelta_of_structure` |
| **Total Read-Only Upstream Closure** | **`59`** | **`923.9 MiB ≤ 1,000`** | **100% unmodified upstream; bit-for-bit `.olean` parity checked!** |

### 3.2 Versioned Adaptation & Recorded Port Diff (`STRC6/k4d13/PORT_DIFF_LOG.md`)

Only **ONE** upstream module requires any modification, and it is created as a new versioned file inside `K4D13` with its minimal diff recorded in `STRC6/k4d13/PORT_DIFF_LOG.md` and checked automatically by `tools/check_port_diff.py`:

| Frozen Upstream Origin | New Versioned `K4D13` Module | Exact Recorded Diff Tags |
|---|---|---|
| `kglow/src/KGLow/Staircase_Realize.lean` (`190` LOC) | `K4D13.Staircase_Realize_Low` (`~185` LOC) | `D-MOD` (adds `public import KGLow.Staircase_Realize` to reuse `KGLow.IsStaircaseValid` without redefining it), `D-NS` (`namespace K4D13`), `D-THRESH` (**1-line weakening** on line 48: `(hΔ : 4 * k - 2 ≤ Δ)` $\to$ `(hΔ : 2 * k - 1 ≤ Δ)` in `c2k_of_staircase_simpleCycle_2k_low`, leaving the entire proof body lines 55–188 byte-identical!). |

*(All other `9` `K4D13` modules are brand-new modules importing frozen `KGen`/`KGLow` declarations read-only; even `K4D13.Sanity_HairyK` and `K4D13.StabilityUnique_D13` import `KGLow.hairyKDelta`, `KGLow.hairyKDelta_sharp`, and `KGLow.iso_hairyKDelta_of_structure` directly without copying a single line of `hairyKDelta` or the isomorphism builder!)*

---

## 4. Complete Module Specification (`10` Modules), Acyclic DAG, and Compile Order

### 4.1 Acyclic Dependency DAG (`STRC6/k4d13/src/K4D13/`)

```text
  [READ-ONLY PREBUILT UPSTREAM (/tmp/K4D13/{kgen_olean,kglow_olean}): 21 KGen + 38 KGLow = 59 modules, peak 923.9 MiB]

  ==========================================================================================================
  [GATE 0A — RISKIEST MODULES BUILT FIRST (#1–#3): small-graph HamAvg theorems + highest-RSS Staircase copy]
    KGen.{HamAvg, CCKP43M.Defs_B} ──────────────────────────► #1 K4D13.HamConn7       (787.8 MiB, ~185 LOC)
    KGLow.K4_PathFree + KGen.{HamAvg, CCKP43M.Defs_B} ──────► #2 K4D13.N9_P7Free      (787.8 MiB, ~210 LOC)
    KGLow.{Step5Bipartite_Sharp,No3T_Accounting,
           Staircase_Expand,Staircase_Realize} ─────────────► #3 K4D13.Staircase_Realize_Low (787.7 MiB, ~185 LOC)
  ==========================================================================================================
  [WALL 1 & WALL 2 ENGINE (#4–#7)]
    #1 K4D13.HamConn7 + KGLow.{Step5Bipartite_Sharp,
           No3T_Compl} + KGen.Step5Bipartite ───────────────► #4 K4D13.Dense7_Core    (787.9 MiB, ~220 LOC)
    #2 K4D13.N9_P7Free + #4 K4D13.Dense7_Core +
           KGLow.{CliquePaddedWoodall,Woodall_Thm4} ────────► #5 K4D13.Wall1_D13      (787.9 MiB, ~245 LOC)
    KGLow.Staircase_Arith (Init ONLY!) ─────────────────────► #6 K4D13.Arith_D13      (112.2 MiB, ~170 LOC)
    #6 K4D13.Arith_D13 + #3 K4D13.Staircase_Realize_Low +
           KGLow.{Staircase_Ham,Staircase_Case2Lower} ──────► #7 K4D13.Wall2_D13      (787.9 MiB, ~255 LOC)
  ==========================================================================================================
  [HEADLINES, SHARPNESS & STABILITY/UNIQUENESS (#8–#10)]
    #5 K4D13.Wall1_D13 + #7 K4D13.Wall2_D13 ────────────────► #8 K4D13.Main           (787.9 MiB, ~115 LOC)
    #8 K4D13.Main + KGLow.Sanity_HairyK ────────────────────► #9 K4D13.Sanity_HairyK  (787.9 MiB, ~95 LOC)
    #8 K4D13.Main + #9 K4D13.Sanity_HairyK +
           KGLow.StabilityUnique_Iso ───────────────────────► #10 K4D13.StabilityUnique_D13 (787.9 MiB, ~240 LOC)
```

*(Strictly acyclic DAG: every edge points strictly forward in compile order `#1 → #10`.)*

### 4.2 Per-Module Specification & Sequential Compile Order (`#1–#10`, After `59` Frozen Upstream Modules)

| Order | Phase | Module (`K4D13.*`) | Direct `public import`s | Core Contents / Exports (`PROOF_K4D13.md` Ref) | Est. LOC | Disk Closure (MiB) | Est. Total `VmRSS` (MiB) |
|---:|:---:|---|---|---|---:|---:|---:|
| **1** | **Gate 0A ★** | `K4D13.HamConn7` | `KGen.HamAvg`, `KGen.CCKP43M.Defs_B` | Directed-`HamAvg` on `Fin 6` + handshaking `∑_{r ∈ R} deg r ≥ 26`, **Thm. 4.2** (`hamConn_seven_of_edges_ge_19`), **Cor. 4.3** (`dense7_ext_deg_le_one`) (§§4.2–4.3) | `~185` | `787.83` | **`805–855`** |
| **2** | **Gate 0A ★** | `K4D13.N9_P7Free` | `KGLow.K4_PathFree`, `KGen.HamAvg`, `KGen.CCKP43M.Defs_B` | `HamAvg` on `Fin 7` proving **Lem. 3.1** (`p7free_n7_edges_le_15`), plus neighborhood `P_7`-free split proving **Thm. 3.2** (`c8free_n_le_9_edges_le_29`) (§3) | `~210` | `787.83` | **`810–860`** |
| **3** | **Gate 0A ★** | `K4D13.Staircase_Realize_Low` | `KGLow.Step5Bipartite_Sharp`, `KGLow.No3T_Accounting`, `KGLow.Staircase_Expand`, `KGLow.Staircase_Realize` | Versioned 2-line adaptation of `KGLow.Staircase_Realize`: **Lem. 6.2** (`c2k_of_staircase_simpleCycle_2k_low` for `2 * k - 1 ≤ Δ`) (§6.2) | `~185` | `787.73` | **`860–910`** |
| **4** | **Wall 1** | `K4D13.Dense7_Core` | `K4D13.HamConn7`, `KGLow.Step5Bipartite_Sharp`, `KGLow.No3T_Compl`, `KGen.Step5Bipartite` | Strong-clique hitting (`10 > 2`), **Thm. 4.4** (`dense7_structure_or_bound`: 5-prop `K_7` core OR `|C| ≤ 6Δ - 12`), and **Lem. 5.3** (`t3_u4_e18_eq70_absurd`: `K_{4,7} ⊇ C_8`) (§§4.3, 5.2) | `~220` | `787.91` | **`825–880`** |
| **5** | **Wall 1** | `K4D13.Wall1_D13` | `K4D13.N9_P7Free`, `K4D13.Dense7_Core`, `KGLow.CliquePaddedWoodall`, `KGLow.Woodall_Thm4` | `h_D13 := [0,3,10,21,29,39,42,56]`, `h_D13_superadd` (**Lem. 5.1**), **Prop. 5.2** (`wall1_T_ge_4_bound_slack`), component extraction (`5T = 15 < 19`) + **Prop. 5.4** (`wall1_T_eq_3_dispatch`) (§5) | `~245` | `787.91` | **`835–890`** |
| **6** | **Wall 2** | `K4D13.Arith_D13` | `KGLow.Staircase_Arith` *(pure `Init`, ZERO Mathlib!)* | **Lem. 6.1** (`strict_deficit_d13`), **Lem. 6.3** (`b0_ham_margin_d13`, `shift_d13_ge`, `lemma_case2a_d13`, `lemma_case2b_d13`) via exact `d ∈ {0,1,2}` `omega`/`grind` identities (§§6.1, 6.3) | `~170` | **`112.22`** | **`240–330`** |
| **7** | **Wall 2** | `K4D13.Wall2_D13` | `K4D13.Arith_D13`, `K4D13.Staircase_Realize_Low`, `KGLow.Staircase_Ham`, `KGLow.Staircase_Case2Lower` | Unified Wall 2 core (**Prop. 6.4** `smallT_core_d13`), `smallT_refute_d13` (Mode A1), `smallT_extremal_structure_d13` (Modes Eq13 & Stab14) (§6.4) | `~255` | `787.91` | **`840–900`** |
| **8** | **Headline** | `K4D13.Main` | `K4D13.Wall1_D13`, `K4D13.Wall2_D13` | Pure-Mathlib **Theorem 1**: `c8free_strongClique_le_d13`, `c8free_strongClique_le_maxDegree_d13`, `c8free_strongClique_le_fin_d13` (§7.1) | `~115` | `787.91` | **`805–855`** |
| **9** | **Sanity** | `K4D13.Sanity_HairyK` | `K4D13.Main`, `KGLow.Sanity_HairyK` | Sharpness & non-vacuity: `hairyKDelta_attains_d13`, `boundary_k4_d13` (`70` edges at `Δ = 13`), `empty_graph_nonvacuity_d13` (§1.2, §7.1) | `~95` | `787.91` | **`810–860`** |
| **10** | **Bonus** | `K4D13.StabilityUnique_D13` | `K4D13.Main`, `K4D13.Sanity_HairyK`, `KGLow.StabilityUnique_Iso` | **Theorem 2** (`c8free_strongClique_stability_d14`, `c8free_strongClique_stability_d13_eq`) & **Theorem 3** (`c8free_strongClique_unique_d13`, exact `≃g KGLow.hairyKDelta 4 Δ` for all `13 ≤ Δ`) (§§7.2–7.3) | `~240` | `787.91` | **`830–885`** |
| **Total** | **Full `K4D13`** | **`10` modules** *(+ `59` read-only upstream)* | `100%` `module` + `--setup`, **ZERO `Mathlib.Tactic.*`** | **Unconditional `k = 4, Δ ≥ 13` Bound + Sharpness + Stability (`Δ ≥ 14` / `Δ = 13` eq.) + Exact Uniqueness (`Δ ≥ 13`)** | **`~1,920`** *(`~1,735` new + `~185` versioned)* | **`112.22–787.91`** | **`240–910 ≤ 1,000`** |

---

## 5. Concrete Small-Graph Lean Proof Methods (Zero `native_decide`, Zero Large `decide`) and Kernel Cost Estimates

A central requirement of `K4D13` is that **all** small-graph theorems (`ex(7, P_7) ≤ 15`, `ex(9, C_8) ≤ 29`, Hamilton-connectedness of 7-vertex graphs with `≥ 19` edges, and the 7-vertex dense core dichotomy) must be proved conceptually in Lean **without `native_decide`** and **without `decide` over graph types or large finite types**. Our proof design achieves this with **near-zero kernel cost** by reducing BOTH small-graph theorems directly to the already-proved, purely algebraic averaging theorem `KGen.HamAvg.weighted_cycle_ham_avg`:

### 5.1 Small-Graph Proof Methods & Concrete Kernel Cost Budget

| Small-Graph Fact | Lean Module | Exact Proof Method (Zero Graph Enumeration!) | Any `decide` Used? | Est. Kernel Time & Peak `VmRSS` |
|---|---|---|---|---|
| **Hamilton-connectedness of 7-vert graphs with `|E| ≥ 19`** (Thm. 4.2 & Cor. 4.3) | `K4D13.HamConn7` | Transport `R := (univ.erase u).erase v` (`card = 5`) via `Fintype.equivFin` to `Fin 5`. Define directed `w : Fin 6 → Fin 6 → ℕ` (`0` = virtual `(v → u)`). Prove `∑ a : Fin 6, ∑ b ∈ univ.erase a, w a b = ∑ r ∈ R, K.degree r` by splitting `a = 0` vs `a = i + 1` via `Fin.sum_univ_succ`; combine with `K.sum_degrees_eq_twice_card_edges` and `K.degree ≤ 6` to get `26 ≤ ∑ w`. Call **`KGen.weighted_cycle_ham_avg`** (`n = 6`, algebraic identity — NEVER evaluates `6! = 720` permutations in the kernel!) to obtain `π : Equiv.Perm (Fin 6)` with `6 ≤ hamWt w π`. Since `∀ a b, w a b ≤ 1`, every term of `hamWt` is `1`; rotate by `k₀ := π.symm 0` to build `[u, r_{p₁}, r_{p₂}, r_{p₃}, r_{p₄}, r_{p₅}, v]` explicitly, and prepend `w ∉ U'` + call `KGen.CCKP43M.list_to_isCycle`! | Only trivial `2 ≤ 6`, `0 < 6`, `3 ≤ 8` (`< 1 ms`) | **`~1.8–2.5 s`**, **`805–855 MiB`** |
| **`ex(7, P_7) ≤ 15`** (Lem. 3.1) | `K4D13.N9_P7Free` | Transport `W` (`card = 7`) via `Fintype.equivFin` to `J' : SimpleGraph (Fin 7)`. Define `w a b := if J'.Adj a b then 1 else 0`. By `KGen.sum_erase_adj J'`, `32 ≤ ∑ w` whenever `16 ≤ |E(J)|`. Call **`KGen.weighted_cycle_ham_avg`** (`n = 7`, purely algebraic — NEVER evaluates `7! = 5040` permutations in the kernel!) to get `π : Equiv.Perm (Fin 7)` with `6 ≤ hamWt w π`. Bound `Z := univ.filter (fun i => w (π i) (π (succMod 7 i)) = 0)` to `Z.card ≤ 1` via `Finset.card_filter_add_card_filter_not`; pick `i₀` covering `Z` and extract the 7-element list `List.ofFn (fun t : Fin 7 => e.symm (π ⟨(i₀.1 + 1 + t.1) % 7, _⟩))` as an explicit `IsSimplePathList J P` of length `7`! | Only trivial `2 ≤ 7`, `0 < 7` (`< 1 ms`) | **`~0.6 s`** (inside `N9_P7Free`) |
| **`ex(9, C_8) ≤ 29`** (Thm. 3.2) | `K4D13.N9_P7Free` | Case split `∀ v, K.degree v ≤ 6` (`2|E| ≤ 54 → |E| ≤ 27`) vs `∃ v, 7 ≤ K.degree v`. Prove `K[N_K(v)]` is `P_7`-free in 15 lines by prepending `v` to any length-`7` path and calling **`KGen.CCKP43M.list_to_isCycle`** (avoiding `K4_P7Free`'s private `pathToWalk`!). Partition `K.edgeFinset` identically to `K4_P7Free` (`N + E_NN + E_NR + E_RR`): at `N.card = 7` (`R.card ≤ 1`) call `p7free_n7_edges_le_15` (`≤ 7 + 15 + 7 + 0 = 29`); at `N.card = 8` (`R.card = 0`) call public `KGLow.two_mul_card_edges_le_of_no_path` (`≤ 8 + 20 = 28`)! | Only `2 ≤ 7` (`< 1 ms`) | **`~2.2–3.2 s`**, **`810–860 MiB`** |
| **Superadditivity of `h_D13`** (Lem. 5.1) | `K4D13.Wall1_D13` | `∀ x y : Fin 8, x.1 + y.1 ≤ 7 → h_D13 x.1 + h_D13 y.1 ≤ h_D13 (x.1 + y.1)` (`64` tiny `ℕ` additions, identical to `KGLow.K4_KST_N15.h_K4_superadd` lines 34–38!) | Tiny `Fin 8 × Fin 8` (`64` pairs, `< 5 ms`) | **`~2.5–3.5 s`**, **`835–890 MiB`** |

**Why kernel cost is tiny:** Neither `HamConn7` nor `N9_P7Free` ever unfolds `Fintype.elems (Equiv.Perm (Fin n))` or enumerates any graph; `KGen.weighted_cycle_ham_avg` already proved the factorial identity abstractly by 2-transitivity! Every single kernel proof term in `K4D13` is purely structural (`Finset` bijections, `List.Nodup` / `IsChain`, `omega` / `grind` linear-quadratic algebra).

### 5.2 Module-by-Module Implementation Notes (`#1–#10`)

1. **`K4D13.HamConn7` (`#1`, `~185` LOC, Gate 0A ★):**
   - Helper `sum_erase_directed_eq_sum_deg`: split `∑ a : Fin 6, ...` with `Fin.sum_univ_succ` into `a = 0` (`∑ j : Fin 5, 1_{K.Adj u (eR j)}`) and `a = i.succ` (`1_{K.Adj (eR i) v} + ∑ j ∈ univ.erase i, 1_{K.Adj (eR i) (eR j)}`), combine with `Finset.sum_add_distrib`, and match each `i : Fin 5` term to `(K.neighborFinset (eR i)).card = K.degree (eR i)` using `univ = {u, v} ∪ R` disjointly!
   - Helper `hamWt_eq_six_forall_one`: if `∑ i : Fin 6, g i ≥ 6` and `∀ i, g i ≤ 1`, then `∀ i, g i = 1` (by contradiction on `g i₀ = 0`: split off `i₀` via `Finset.add_sum_erase` to get `∑ ≤ 5`, `omega`!).
   - Build the explicit 7-element list `[u, r₁, r₂, r₃, r₄, r₅, v]` directly from `p t := π ⟨(k₀.1 + t) % 6, _⟩` for `t = 1..5`; proving `Nodup` and `IsChain K.Adj` on a fixed-length 7-element literal list (`[u, a₁, a₂, a₃, a₄, a₅, v]`) is literally 15 lines of `simp` + `List.isChain_cons_cons` — ZERO recursion needed!

2. **`K4D13.N9_P7Free` (`#2`, `~210` LOC, Gate 0A ★):**
   - `p7free_n7_edges_le_15`: `by_contra` gives `16 ≤ J.edgeFinset.card`; transport via `e := Fintype.equivFin W`; `KGen.weighted_cycle_ham_avg` gives `π : Equiv.Perm (Fin 7)` with `6 ≤ hamWt w π`; obtain `i₀ : Fin 7` with `∀ i ≠ i₀, J'.Adj (π i) (π (succMod 7 i))`; instantiate the literal 7-element list `[v₀, v₁, v₂, v₃, v₄, v₅, v₆]` where `v_t := e.symm (π ⟨(i₀.1 + 1 + t) % 7, _⟩)`! Again, fixed-length 7-element literal list makes `Nodup` and `IsChain` trivial (`~12` lines)!
   - `c8free_n_le_9_edges_le_29`: reuses `KGLow.card_filter_mem_edgeFinset_eq_degree` and `KGLow.two_mul_card_edges_le_of_no_path` (`ℓ = 7`), plus `KGen.CCKP43M.list_to_isCycle` for the `P_7` $\to$ `C_8` lift!

3. **`K4D13.Staircase_Realize_Low` (`#3`, `~185` LOC, Gate 0A ★):**
   - Exact versioned copy of `KGLow/Staircase_Realize.lean` changing ONLY `(hΔ : 4 * k - 2 ≤ Δ)` $\to$ `(hΔ : 2 * k - 1 ≤ Δ)` on line 48 (verified: line 162 `hq_k : k + 2 * (t / 2) ≤ Δ` and line 170 `omega` both close verbatim from `t < eList.length ≤ k` and `2 * k - 1 ≤ Δ`!). Recorded verbatim in `STRC6/k4d13/PORT_DIFF_LOG.md`.

4. **`K4D13.Dense7_Core` (`#4`, `~220` LOC):**
   - `dense7_hits_all_edges`: proves `∀ e ∈ C, ∃ u ∈ U', u ∈ e` when `U'.card = 7` and `19 ≤ (C.filter fun e => ∀ v ∈ e, v ∈ U').card`. Counts `completeEdges Z` (`Z := U' \ (N_G(a) ∪ N_G(b))`, `5 ≤ Z.card`) via `2 * (completeEdges Z).card = Z.card * (Z.card - 1) ≥ 20` (reusing `KGLow.No3T_Compl.two_mul_inducedEdges_add_complEdges` on `⊥` or direct `Z.offDiag` bound!), compares with `(completeEdges U' \ C_in).card ≤ 21 - 19 = 2`, extracts `s(x, y) ∈ C_in ∩ completeEdges Z`, contradicting `hC.2`!
   - `dense7_structure_or_bound`: dispatches `∀ x ∈ U', ∀ y ∈ U', x ≠ y → G.Adj x y` (Outcome A: 5 stability properties + `C.card ≤ 7 * (Δ - 3)`) vs non-adjacent `x, y ∈ U'` (Outcome B: `common_neighbors_ge_of_nonadj_sharp` $\implies$ `min |N_x^ext| |N_y^ext| ≤ 2`, handshaking on `G[U']` $\implies$ `C.card ≤ 6 * Δ - 12`).
   - `t3_u4_e18_eq70_absurd`: 4-line union bound over `U.erase u₀` (`card = 3`) using `common_neighbors_ge_of_nonadj_sharp` (`|S_{u₀} \ S_u| ≤ 2`) $\implies$ `7 ≤ |⋂_{u ∈ U} S_u|` $\implies$ `KGen.complete_bipartite_isCycle_two_mul` at `k = 4`!

5. **`K4D13.Wall1_D13` (`#5`, `~245` LOC):**
   - `h_D13`, `h_D13_superadd`, `c8free_edges_le_hD13` (`t ≤ 3` trivial, `t = 4` `c8free_n_le_9_edges_le_29`, `t ∈ {5, 6, 7}` `KGLow.card_edges_le_hCPW_component` with `woodall_thm4_c2kfree`).
   - `section ClassicalBridge ... end ClassicalBridge`: `card_delGraph_edges_le_hD13` (same pattern as `KGLow.K4_KST_N15.card_delGraph_edges_le_hK4`), plus `exists_dense7_comp_of_t3_ge_19` (if `T = 3` and `19 ≤ (delGraph H U).edgeFinset.card`, proves `∃ c₀, c₀.supp.ncard = 7 ∧ 19 ≤ ((delGraph H U).induce c₀.supp).edgeFinset.card`, then lifts `c₀.supp` to `U' : Finset V` with `U'.card = 7` and `19 ≤ (C.filter fun e => ∀ v ∈ e, v ∈ U').card`!).
   - Public `wall1_T_ge_4_bound_slack` (Prop. 5.2) and `wall1_T_eq_3_dispatch` (Prop. 5.4), both with ZERO `open scoped Classical` in public headers!

6. **`K4D13.Arith_D13` (`#6`, `~170` LOC, Tier A `112.22 MiB` — `Init` ONLY!):**
   - Imports ONLY `KGLow.Staircase_Arith`. Proves `strict_deficit_d13`, `b0_ham_margin_d13`, `shift_d13_ge`, `lemma_case2a_d13`, `lemma_case2b_d13` using the exact single-variable quadratic identities in `PROOF_K4D13.md` §6.3 (`d = 0, 1, 2`; `j = 0` vs `1 ≤ j`; `grind` + `int_sq_nonneg` + `omega`). Zero Mathlib!

7. **`K4D13.Wall2_D13` (`#7`, `~255` LOC):**
   - Clean, unified `smallT_core_d13` handling all three modes (`δ = 0`, `Δ = 13 ∧ δ = 1`, `14 ≤ Δ ∧ δ = Δ - 13`) by reusing `KGLow.sortRel`, `Nat.findGreatest`, `KGLow.no3T_master_ineq` (`4 ≤ Δ` holds!), `KGLow.no3T_subset_compl_bound` (`4 ≤ Δ` holds!), `KGLow.prefix_partition`, `KGLow.exists_simpleCycle_2k_of_strict_avg`, and `K4D13.c2k_of_staircase_simpleCycle_2k_low` (`7 ≤ Δ` holds!).
   - Exports `smallT_refute_d13` and `smallT_extremal_structure_d13`. (Pre-planned F1 split trigger: if `Wall2_D13` approaches `950 MiB` or `350` LOC, split into `Wall2_Case2_D13` [~140 LOC] + `Wall2_D13` [~130 LOC] mirroring `KGLow`'s E8 split!)

8. **`K4D13.Main` (`#8`, `~115` LOC), `K4D13.Sanity_HairyK` (`#9`, `~95` LOC), `K4D13.StabilityUnique_D13` (`#10`, `~240` LOC):**
   - Pure-Mathlib headlines (`c8free_strongClique_le_d13`, `_maxDegree_d13`, `_fin_d13`), sharpness (`hairyKDelta_attains_d13`, `boundary_k4_d13`, `empty_graph_nonvacuity_d13`), stability (`c8free_strongClique_stability_d14`, `c8free_strongClique_stability_d13_eq`), and exact extremal uniqueness (`c8free_strongClique_unique_d13` via `KGLow.iso_hairyKDelta_of_structure`!).

---

## 6. Mandatory Gate 0A Calibration, Build Protocol, and Verification Gates (`V1–V6`)

### 6.1 Gate 0A: Build Upstream Read-Only Closure + Riskiest `K4D13` Modules (`#1–#3`) FIRST!

Before implementing `#4–#10`, execute **Gate 0A** to empirically retire every technical risk on Day 1:
1. **Tooling setup (`STRC6/k4d13/tools/`):** Copy `STRC6/kglow/tools/{gen_setup.py,lean_build.py,check_port_diff.py}` into `STRC6/k4d13/tools/`, configuring:
   - `KGEN_OUT=/tmp/K4D13/kgen_olean`, `KGLOW_OUT=/tmp/K4D13/kglow_olean`, `OUT=/tmp/K4D13/olean`, `SETUP=/tmp/K4D13/setup`,
   - `--src-root /workspace/research/STRC6/kgen/src --src-root /workspace/research/STRC6/kglow/src --src-root /workspace/research/STRC6/k4d13/src`,
   - `PROGRESS=/workspace/research/STRC6/k4d13/BUILD_PROGRESS.md`, `RUNNER=/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600`.
2. **Gate 0A-1 (Frozen `KGen` + `KGLow` Read-Only Upstream Closure — `59` Modules):**
   - Check upstream source checksums: `cd /workspace/research/STRC6/kgen && sha256sum -c HASHES.sha256` (`33/33` OK) and `cd /workspace/research/STRC6/kglow && sha256sum -c HASHES.sha256` (`40/40` OK).
   - Compile the `21` frozen `KGen` modules into `/tmp/K4D13/kgen_olean/` and the `38` frozen `KGLow` modules into `/tmp/K4D13/kglow_olean/` from unmodified sources; assert **bit-for-bit `.olean` SHA-256 parity** (`21/21` vs `kgen/OLEAN_HASHES_build.sha256` and `38/38` vs `kglow/OLEAN_HASHES_build.sha256`) and `max PassMax ≤ 950 MiB` (expected `923.9 MiB`).
3. **Gate 0A-2 (Riskiest `K4D13` Modules FIRST — `#1 HamConn7`, `#2 N9_P7Free`, `#3 Staircase_Realize_Low`):**
   - Implement and compile `#1`, `#2`, and `#3` sequentially, measuring `VmHWM`, `ru_maxrss`, `PassMax = max(VmHWM, ru_maxrss)`, `smaps(Rss, Anon, File)`, and wall time.
   - Verify `#print axioms` on `K4D13.hamConn_seven_of_edges_ge_19`, `K4D13.p7free_n7_edges_le_15`, `K4D13.c8free_n_le_9_edges_le_29`, and `K4D13.c2k_of_staircase_simpleCycle_2k_low` are strictly `⊆ {propext, Classical.choice, Quot.sound}` and zero `native_decide`/`Lean.ofReduceBool`.

**Gate 0A Decision Criteria:**
- **PASS (`3/3` compile cleanly, `0` warnings, `max PassMax ≤ 950 MiB`, clean axioms, `59/59` upstream parity):** Proceed directly to `#4–#10`!
- **TIGHT (`950 < PassMax ≤ 1,000 MiB` on `Staircase_Realize_Low`):** Apply **Fallback F1** (split `hclaim1` degree-`≤ 2` counting into `K4D13.Staircase_Claim1` [~85 LOC] + `K4D13.Staircase_Realize_Low` [~110 LOC]) before continuing.
- **OVER `1,000 MiB` after F1 split:** STOP immediately per `E8` with `"BLOCKED: memory <module> <numbers>"`.

### 6.2 Verification Gates (`V1–V6`) for Build & Independent Verification

1. **Gate V1 — Cold Sequential Replay (`STRC6/k4d13/replay.sh`):**
   - Starts from empty `/tmp/K4D13_AUDIT/{kgen_olean,kglow_olean,olean,setup}`.
   - Rebuilds all `21` frozen `KGen` + `38` frozen `KGLow` + `10` `K4D13` modules sequentially via `run_low_lean_candidate_v3.sh 600` (`lean -j1 -M 1400 -s 65536 -DElab.async=false --setup=...`), asserting `69/69` `rc = 0`, `0` warnings on all `10` `K4D13` modules, **`max(VmHWM, ru_maxrss) ≤ 1,000.0 MiB`** on `69/69` compiles, and bit-for-bit `.olean` SHA-256 parity (`live == cold`, `21/21` `KGen`, `38/38` `KGLow`, `10/10` `K4D13` recorded in `STRC6/k4d13/OLEAN_HASHES_build.sha256`).
2. **Gate V2 — Axiom Audit (`audit/CheckAxioms.lean`):**
   - `#print axioms` strictly `⊆ {propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`) on ALL public declarations:
     - `K4D13.hamConn_seven_of_edges_ge_19`, `K4D13.dense7_ext_deg_le_one`, `K4D13.p7free_n7_edges_le_15`, `K4D13.c8free_n_le_9_edges_le_29`, `K4D13.c2k_of_staircase_simpleCycle_2k_low`, `K4D13.dense7_structure_or_bound`, `K4D13.t3_u4_e18_eq70_absurd`, `K4D13.wall1_T_ge_4_bound_slack`, `K4D13.wall1_T_eq_3_dispatch`, `K4D13.smallT_refute_d13`, `K4D13.smallT_extremal_structure_d13`,
     - **`K4D13.c8free_strongClique_le_d13`**, **`K4D13.c8free_strongClique_le_maxDegree_d13`**, **`K4D13.c8free_strongClique_le_fin_d13`**,
     - **`K4D13.hairyKDelta_attains_d13`**, **`K4D13.boundary_k4_d13`**, **`K4D13.empty_graph_nonvacuity_d13`**,
     - **`K4D13.c8free_strongClique_stability_d14`**, **`K4D13.c8free_strongClique_stability_d13_eq`**, **`K4D13.c8free_strongClique_unique_d13`**.
3. **Gate V3 — Hygiene, LOC Cap, Cleanliness & Frozen Upstream Integrity:**
   - Every `.lean` file in `STRC6/k4d13/src/` has `≤ 395` LOC.
   - Comment-stripped regex scan across all `.lean` files in `STRC6/k4d13/src/`:
     `\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|unsafe|partial|implemented_by|extern|csimp|opaque|debug)\b|^\s*set_option\b|^\s*local\s+instance\b|import\s+Mathlib\.Tactic|import\s+Mathlib$|#eval` $\implies$ **`0` matches**.
   - `find /workspace/research/STRC6/k4d13 -name '*.olean' -o -name '*.ir*' -o -name '*.setup.json'` $\implies$ **`0` files**.
   - Frozen upstream integrity: `cd /workspace/research/STRC6/kgen && sha256sum -c HASHES.sha256` (`33/33` OK) AND `cd /workspace/research/STRC6/kglow && sha256sum -c HASHES.sha256` (`40/40` OK).
4. **Gate V4 — Automated Port-Diff Audit (`tools/check_port_diff.py`):**
   - Verifies the exact minimal recorded diff of `K4D13.Staircase_Realize_Low` against frozen `KGLow.Staircase_Realize` in `STRC6/k4d13/PORT_DIFF_LOG.md` (confirming only `D-MOD`/`D-NS`/`D-THRESH` lines differ).
5. **Gate V5 — Independent Pure-Mathlib Type Audit (`audit/AuditTypes.lean`):**
   - Compiles with **ZERO `open Classical` / `open scoped Classical`** and instantiates every headline, sharpness, stability, and uniqueness signature verbatim (including universe polymorphism check on `ULift.{1} (Fin 0)`).
6. **Gate V6 — Adversarial Tamper Suite (`T1–T6` in `/tmp/K4D13_AUDIT/tamper/`):**
   - `T1`: Strengthen bound in `K4D13.Main.c8free_strongClique_le_d13` to `7 * (Δ - 3) - 1` $\implies$ Lean rejects (`rc ≠ 0`; refuted by `KGLow.hairyKDelta 4 13` with `70 > 69`).
   - `T2`: Lower threshold `13 ≤ Δ` to `12 ≤ Δ` in `K4D13.Main` / `Wall1_D13` / `Arith_D13` $\implies$ Lean rejects (`rc ≠ 0`; mathematically breaks at `T = 4`, `T = 3`, and `d = 0, 2`!).
   - `T3`: Drop `hC8` or `hmax` in `K4D13.Main.c8free_strongClique_le_d13` $\implies$ Lean rejects (`rc ≠ 0`).
   - `T4`: Lower `19 ≤ K.edgeFinset.card` to `18 ≤ K.edgeFinset.card` in `K4D13.HamConn7.hamConn_seven_of_edges_ge_19` $\implies$ Lean rejects (`rc ≠ 0`; `2 * 18 - 12 = 24 < 25` fails `omega`!).
   - `T5`: Lower `15` to `14` in `K4D13.N9_P7Free.p7free_n7_edges_le_15` $\implies$ Lean rejects (`rc ≠ 0`; false by `K_6 ⊔ K_1`!).
   - `T6a` & `T6b`: Inject `sorry` into temp copies of `K4D13.HamConn7` and `K4D13.N9_P7Free` separately and rebuild to `K4D13.Main` $\implies$ `#print axioms K4D13.c8free_strongClique_le_d13` reports `sorryAx` in **both** cases, proving `Main` genuinely depends on both small-graph theorems!

---

## 7. Risk Register and Concrete Fallbacks

| # | Risk | Likelihood | Severity | Quantitative Trigger | Exact Mitigation / Fallback |
|---|---|---:|---:|---|---|
| **R1** | **`K4D13.Staircase_Realize_Low` (`#3`) or `K4D13.Wall2_D13` (`#7`) approaches `950–1,000 MiB` VmRSS** (anchored to `KGLow.Staircase_Realize` at `897.5 MiB`) | Medium (`25%`) | High | Gate 0A or live build observes `PassMax > 950 MiB` | **Fallback F1 (Clean 2-Way Split):** (a) Split `Staircase_Realize_Low` into `Staircase_Claim1` (`~85` LOC: degree-`≤ 2` bound `κ(e_t) + t/2 ≤ m - 1`) + `Staircase_Realize_Low` (`~110` LOC), dropping RSS by `~50–70 MiB` (to `~830–850 MiB`); (b) Split `Wall2_D13` into `Wall2_Case2_D13` (`~135` LOC) + `Wall2_D13` (`~130` LOC), matching `KGLow`'s proven E8 split (`≤ 846 MiB`). If still `> 1,000 MiB`, STOP per `E8` (`"BLOCKED: memory <module> <numbers>"`). |
| **R2** | **`K4D13.Wall1_D13` (`#5`) exceeds `350` LOC or `950 MiB`** (combines `h_D13` superadditivity, `T ≥ 4` bound, and `T = 3` component extraction) | Low (`15%`) | Medium | LOC `> 350` or `PassMax > 950 MiB` | **Fallback F1:** Split cleanly into `K4D13.Wall1_H13` (`~140` LOC: `h_D13`, `card_delGraph_edges_le_hD13`, `wall1_T_ge_4_bound_slack`) and `K4D13.Wall1_T3` (`~140` LOC: `exists_dense7_comp_of_t3_ge_19`, `wall1_T_eq_3_dispatch`). |
| **R3** | **Directed-`HamAvg` sum-reindexing boilerplate in `K4D13.HamConn7` (`#1`)** (matching `Fin 6` sum to `∑ r ∈ R, K.degree r`) | Low (`15%`) | Low | `Fin.sum_univ_succ` + `erase` friction exceeds `~60` lines | Use `K.card_neighborFinset_eq_degree` + `Finset.card_eq_sum_ones` + partitioning `Finset.univ` into `insert u (insert v R)` via `Finset.sum_insert` (zero tricky index-shifting!). Verified mathematically on all `9,744 / 9,744` pairs in `/tmp/k4d13/exp6_final_checks.py`. |
| **R4** | **Optional bonus module `K4D13.StabilityUnique_D13` (`#10`) hits unexpected LOC/memory friction** | Very Low (`5%`) | Low | `#10` exceeds `395` LOC or `950 MiB` | **Fallback F1:** Pre-split into `K4D13.Stability_D13` (`~140` LOC: `c8free_strongClique_stability_d14`, `_d13_eq`) + `K4D13.Unique_D13` (`~120` LOC: `extremal_structure_from_stability` + `KGLow.iso_hairyKDelta_of_structure`). **Fallback F2 (Core-Headline Scope):** Notice `#1–#9` already ship the entire required headline `c8free_strongClique_le_d13` (`+ _maxDegree_d13`, `_fin_d13`, `boundary_k4_d13`, `empty_graph_nonvacuity_d13`) completely independently of `#10`! |
| **R5** | **Host memory contention (`rc = 75` from `run_low_lean_candidate_v3.sh`)** | Medium (`25%`) | Low | Runner returns `rc = 75` | `tools/lean_build.py` automatically sleeps `20 s` and retries `rc = 75` up to `30 min` with zero partial `.olean` writes. |

---

## 8. Readiness Verdict

- Companion paper proof [PROOF_K4D13.md](file:///workspace/research/STRC6/k4d13/PROOF_K4D13.md): **100% complete, line-by-line, zero gaps** — all `36` $(|U|, T)$ cells closed for $\Delta \ge 13$; both small-graph theorems (`ex(7, P_7) ≤ 15` $\implies$ `ex(9, C_8) ≤ 29`, and Hamilton-connectedness of all 7-vertex graphs with `|E| ≥ 19`) proved conceptually via `KGen.weighted_cycle_ham_avg`; exact stability ($\Delta \ge 14$ linear-gap and $\Delta = 13$ equality) and exact extremal uniqueness ($\Delta \ge 13$) proved unconditionally; every identity and small-graph fact verified independently in `/tmp/k4d13/`.
- Lean 4 architecture (`10` `K4D13` modules importing `59` frozen read-only `KGen`+`KGLow` `.olean`s built from unmodified sources into `/tmp/K4D13/`): strictly acyclic DAG, `~95–255` LOC/module (`≤ 395` cap), **zero** `native_decide`, **zero** large-type `decide`, **zero** `Mathlib.Tactic.*`, **zero** `open scoped Classical` in public headers, projected cold `PassMax = 240–910 MiB ≤ 1,000 MiB` on every module, Gate 0A front-loads `#1–#3` + upstream parity, and all `E1`–`E8` errata and `V1`–`V6` verification gates specified.

Status: READY
