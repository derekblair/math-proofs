# Lean 4 Formalization Plan (`STRC6/kglow/PLAN_KGL.md`): Unconditional Lowered General-$k$ Strong-Clique Theorem (Package `KGLow`, Route R1)

- **Date:** 2026-11-30 (PST)
- **Target Theorem:** **Theorem R1** ($f(k) := \text{if } k \le 9 \text{ then } 4k - 2 \text{ else } \lfloor 22k / 5 \rfloor - 4$), **Corollary R1a** (exact $\Delta \ge 4k - 2$ for all $3 \le k \le 9$), **Corollary R1b** (hairy-$K_{2k-1}$ sharpness & non-vacuity), **Theorem R1-Stab** (linear-gap stability & exact `SimpleGraph.Iso` extremal uniqueness at $\Delta \ge f(k) + 1$), and **Theorem R1-K4** (unconditional Zero-Woodall $k = 4, \Delta \ge 14$ corollary), completely proved line-by-line in companion [PROOF_R1.md](file:///workspace/research/STRC6/kglow/PROOF_R1.md) (zero gaps).
- **Toolchain & Pinned Mathlib:** Lean 4 **`v4.33.1`** (`/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`), Mathlib commit **`0df444a3`** (`/workspace/conjectures/formal-conjectures/.lake/packages/mathlib`), `LEAN_PATH` from `/tmp/mlp.txt`.
- **Target Package Location:** `/workspace/research/STRC6/kglow/src/KGLow/` (with ALL build artifacts — compiled read-only `KGen` `.olean`s, `KGLow` `.olean`/`.ir`, and `--setup` JSONs — strictly under `/tmp/KGLOW/`; **zero** `.olean`/`.ir`/`.setup.json` files inside `/workspace/research/STRC6/kglow/`, and **zero** edits to frozen `STRC6/kgen/` or any other `STRC6` directory).
- **Result Nature:** **100% UNCONDITIONAL pure-Mathlib theorem (Milestones M1 + M2 combined)** — axioms strictly `⊆ {propext, Classical.choice, Quot.sound}` across all headline, corollary, sharpness, non-vacuity, stability, and uniqueness theorems, with zero SAT/LRAT/TCB. (Section 7 also specifies the clean **M1-only Fallback Deliverable** — parametric general-$k$ engine + unconditional $k = 4, \Delta \ge 14$ — if M2 ever blocks.)
- **Locked Memory & Hygiene Policy (`PLAN_KG_ERRATA.md` E1–E7):** Every module compiles under **`max(VmHWM, ru_maxrss) ≤ 1,000 MiB` TOTAL `VmRSS`** via Lean `v4.33.1` **`module` + `public import` + `--setup` JSON** (omitting `.olean.private`/`.olean.server`), strict `≤ 395`-LOC module cap, **zero `Mathlib.Tactic.*` imports** (`E4b`), and per-compile telemetry via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` (`E2`, `E7`).

---

## 1. Exact Pure-Mathlib Headline Statements, Corollaries, Sharpness, Stability & Uniqueness

All public signatures obey `PLAN_KG_ERRATA.md` **E1** (zero `open scoped Classical` in public headers; caller supplies `[DecidableRel G.Adj]`, and `[DecidableEq V]` ONLY on `c2kfree_strongClique_stability`) and **E5** (`SimpleGraph.fromEdgeSet (C : Set (Sym2 V))` in extremal uniqueness; anti-vacuity directly applies the main theorem).

### 1.1 Transparent Threshold Definition (`KGLow/Staircase_Arith.lean`, re-exported by `KGLow/Main.lean`)

```lean
namespace KGLow

/-- Lowered general-`k` threshold for Route R1:
    exact `4 * k - 2` for `3 ≤ k ≤ 9` (`10, 14, 18, 22, 26, 30, 34`),
    and `22 * k / 5 - 4` for `k ≥ 10` (`40, 44, 48, ...`).
    Strictly dominates `max (4 * k - 2) (22 * k / 5 - 4)` at `k = 8, 9` (`30, 34` vs `31, 35`)
    and matches it identically for all other `k ≥ 3`. -/
def threshR1 (k : ℕ) : ℕ :=
  if k ≤ 9 then 4 * k - 2 else 22 * k / 5 - 4
```

*(Arithmetic sanity: for all `3 ≤ k`, `10 ≤ 4 * k - 2 ≤ threshR1 k ≤ max (4 * k - 2) (22 * k / 5 - 4)` and `k < threshR1 k`, so `Δ - k + 1` and `(2 * k - 2) * Δ - (2 * k - 1) * (k - 1)` never underflow in `ℕ`.)*

### 1.2 Unconditional Pure-Mathlib Headline Theorems (`KGLow/Main.lean`, M1 + M2)

```lean
/-- **Theorem R1 (`k ≥ 3`, `threshR1 k ≤ Δ`, Unconditional Pure Mathlib):**
    In any finite `C_{2k}`-free simple graph `G` with `G.maxDegree ≤ Δ` and `threshR1 k ≤ Δ`,
    every strong clique `C` of `E(G)` (pairwise `G.lineGraph.edist ≤ 2`) satisfies
    `C.card ≤ (2 * k - 1) * (Δ - k + 1)`. -/
theorem KGLow.c2kfree_strongClique_le
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1)

/-- **Corollary R1a (Exact `4 * k - 2` Threshold for ALL `3 ≤ k ≤ 9`, Unconditional):** -/
theorem KGLow.c2kfree_strongClique_le_4k_sub_2
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hk9 : k ≤ 9) (hΔ : 4 * k - 2 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1)

/-- **Corollary (`max (4 * k - 2) (22 * k / 5 - 4)` Form, Unconditional):** -/
theorem KGLow.c2kfree_strongClique_le_max_form
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : max (4 * k - 2) (22 * k / 5 - 4) ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1)

/-- **Corollary (`Δ = G.maxDegree`, `threshR1 k ≤ G.maxDegree`):** -/
theorem KGLow.c2kfree_strongClique_le_maxDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ G.maxDegree)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (G.maxDegree - k + 1)

/-- **Fin Specialization (`V = Fin N`):** -/
theorem KGLow.c2kfree_strongClique_le_fin
    {N k Δ : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 (Fin N)))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ (2 * k - 1) * (Δ - k + 1)

/-- **Unconditional `k = 4, Δ ≥ 14` Corollary (`KGLow.K4_KST_N15`, also re-exported by `Main`):**
    Proved directly in Milestone M1 WITHOUT Woodall's theorem (pure-`ℕ` KST + `P_7`-free). -/
theorem KGLow.c8free_strongClique_le_d14
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 14 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC8 : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 8)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
    C.card ≤ 7 * (Δ - 3)
```

### 1.3 Sharpness & Non-Vacuity (`KGLow/Sanity_HairyK.lean`)

Versioned adaptation of `KGen/Sanity_HairyK.lean` (lines 1–292 byte-identical modulo `D-NS`, recorded in `PORT_DIFF_LOG.md`), exporting:
- `KGLow.hairyKDelta`, `KGLow.instDecidableRelHairyKDelta`, `KGLow.hairyKDelta_sharp` (`3 ≤ k, 2 * k - 1 ≤ Δ`),
- `KGLow.hairyKDelta_attains_theoremR1` (for all `3 ≤ k, threshR1 k ≤ Δ`, directly invoking `KGLow.c2kfree_strongClique_le_maxDegree` per E5),
- Concrete boundary witnesses instantiating Theorem R1 at the exact lower boundary:
  - `KGLow.boundary_k3_d10` (`(hairyKDelta 3 10).edgeFinset.card = 40 ∧ maxDegree = 10 ∧ ...`),
  - `KGLow.boundary_k4_d14` (`(hairyKDelta 4 14).edgeFinset.card = 77 ∧ maxDegree = 14 ∧ ...`),
  - `KGLow.boundary_k8_d30` (`(hairyKDelta 8 30).edgeFinset.card = 345 ∧ maxDegree = 30 ∧ ...`),
  - `KGLow.boundary_k9_d34` (`(hairyKDelta 9 34).edgeFinset.card = 442 ∧ maxDegree = 34 ∧ ...`),
  - `KGLow.boundary_k10_d40` (`(hairyKDelta 10 40).edgeFinset.card = 589 ∧ maxDegree = 40 ∧ ...`),
- `KGLow.empty_graph_nonvacuity` (`V = Fin 0`, `3 ≤ k`, `threshR1 k ≤ Δ`).

### 1.4 Unconditional Linear-Gap Stability & Exact Extremal Uniqueness (`KGLow/StabilityUnique.lean`)

```lean
/-- **Theorem R1-Stab(1) (Linear-Gap Stability at `threshR1 k + 1 ≤ Δ`, Unconditional):**
    Explicit `[DecidableEq V]` per `PLAN_KG_ERRATA.md` E1. -/
theorem KGLow.c2kfree_strongClique_stability
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k + 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (hbig : (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (threshR1 k + 1) ≤ C.card) :
    ∃ U : Finset V, U.card = 2 * k - 1 ∧
      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
      (∀ w : V, w ∉ U → (U.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U, (Finset.univ.filter fun w => w ∉ U ∧ s(u, w) ∈ C).card ≤ Δ - (2 * k - 2))

/-- **Theorem R1-Stab(2) (Exact Extremal Uniqueness at `threshR1 k + 1 ≤ Δ`, Unconditional):**
    Pure Mathlib `SimpleGraph.fromEdgeSet (C : Set (Sym2 V))` per `PLAN_KG_ERRATA.md` E5. -/
theorem KGLow.c2kfree_strongClique_unique_extremal
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k + 1 ≤ Δ)
    (hmax : G.maxDegree ≤ Δ)
    (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
    (C : Finset (Sym2 V))
    (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
    (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
      G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2)
    (heq : C.card = (2 * k - 1) * (Δ - k + 1)) :
    Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g
      KGLow.hairyKDelta k Δ)
```

Plus direct corollaries `KGLow.c2kfree_strongClique_unique_4k_sub_1` (`3 ≤ k ∧ k ≤ 9 ∧ 4 * k - 1 ≤ Δ`) and `KGLow.c8free_strongClique_stability_d15` / `KGLow.c8free_strongClique_unique_d15` (the latter also provable unconditionally inside Milestone M1 without Woodall!).

### 1.5 Standalone Woodall (1972) Theorem 4 Signatures (`KGLow/Woodall_Thm4.lean`, M2)

```lean
/-- Woodall (1972) Theorem 4 hypothesis for `C_{2k}`-free graphs (`n ≥ 4k - 3`),
    declared in `KGLow.CliquePaddedWoodall` so Milestone M1 stays cleanly parametric. -/
def KGLow.WoodallThm4Prop (k : ℕ) : Prop :=
  ∀ {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
    4 * k - 3 ≤ Fintype.card W →
    (¬ ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = 2 * k) →
    F.edgeFinset.card ≤ Fintype.card W * Fintype.card W / 4

/-- Full Woodall (1972) Theorem 4 (proved unconditionally in `KGLow.Woodall_Thm4`, pure Mathlib): -/
theorem KGLow.woodall_thm4_cycles
    {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 3 ≤ Fintype.card W)
    (he : Fintype.card W * Fintype.card W / 4 < F.edgeFinset.card)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓ_hi : ℓ ≤ (Fintype.card W + 3) / 2) :
    ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = ℓ

/-- Discharges `WoodallThm4Prop k` unconditionally for every `k ≥ 3`
    (expanded pure-Mathlib signature so `Woodall_Thm4` has ZERO dependency on `CliquePaddedWoodall` or `KGen`;
     definitionally matches `WoodallThm4Prop k` at the call site in `KGLow.Main`): -/
theorem KGLow.woodall_thm4_c2kfree {k : ℕ} (hk : 3 ≤ k)
    {W : Type*} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hn : 4 * k - 3 ≤ Fintype.card W)
    (hC2k : ¬ ∃ (u : W) (p : F.Walk u u), p.IsCycle ∧ p.length = 2 * k) :
    F.edgeFinset.card ≤ Fintype.card W * Fintype.card W / 4
```

---

## 2. Locked Memory Policy (`TOTAL VmRSS ≤ 1,000 MiB`), Measured Import Closures, and `module` + `--setup` Rules

### 2.1 Ground-Truth Measured Import Closures on Pinned Mathlib `0df444a3`

Using read-only inspection via `KGen`'s exact `gen_setup.py` discovery logic against `/tmp/mlp.txt` and frozen `STRC6/kgen/src/` (see `/tmp/kglplan/measure_closures.py` and the inline check in Section 10 of `PROOF_R1.md`), we measured the **exact** public-transitive `.olean + .ir` mapped disk sizes (excluding `.olean.private`/`.olean.server`) and anchored them directly to `KGen`'s live cold replay telemetry ([kgen/VERIFY_KG.md §2](file:///workspace/research/STRC6/kgen/VERIFY_KG.md#L26-L60)):

| Import Tier (`KGLow`) | Transitive Modules | `module` + `--setup` Disk (`.olean` + `.ir`) | Live `VERIFY_KG.md` Anchor (`smaps File` / Cold `PassMax`) | Projected `KGLow` `RssFile` | Projected Total `VmRSS` (`≤ 365` LOC) |
|---|---:|---:|---|---:|---:|
| **Tier A (`Staircase_Arith`)**: `Init` ONLY *(ZERO Mathlib, ZERO `SimpleGraph`!)* | `631` | **`112.2 MiB`** (`94.7 + 17.5`) | `-675.4 MiB` below `KGen.Defs` | **`~95–110 MiB`** | **`~230–310 MiB`** |
| **Tier B (`Woodall_Bondy`, `Woodall_ExtDeg`, `K4_P7Free`)**: `SimpleGraph.{Basic,Finite,DegreeSum,Paths}`, `Algebra.Order.BigOperators.Group.Finset` *(ZERO `KGen`, ZERO `Tutte`, ZERO `LineGraph`!)* | `2,607` | **`761.8 MiB`** (`480.7 + 281.1`) | **`-25.8 MiB` BELOW** `KGen.Defs` (`787.6 MiB` disk $\to$ `641.2 MiB` File, `781.3 MiB` `PassMax`) | **`~615–635 MiB`** | **`~765–855 MiB`** |
| **Tier B+ (`Woodall_Vine`, `Woodall_Thm4`)**: Tier B `+ Connectivity.{Connected,Finite}` *(ZERO `KGen`, ZERO `Tutte`, ZERO `LineGraph`!)* | `2,610–2,614` | **`763.1–763.5 MiB`** (`482.3 + 281.3`) | **`-24.1 MiB` BELOW** `KGen.Defs` | **`~618–638 MiB`** | **`~790–885 MiB`** |
| **Tier C (`KGLow` Engine & Headlines)**: frozen `KGen.{Defs,UnifiedAccounting,Step5Bipartite,HamAvg,CycleInterp_Main}` (`+ Data.Finset.Powerset` for `K4_KST_N15`) *(ZERO `Mathlib.Tactic.*`, ZERO `Finset.Sort`!)* | `2,705–2,706` | **`787.7–788.0 MiB`** (`500.8 + 287.1`) | Exact match to `KGen.UnifiedAccounting` (`787.7 MiB` $\to$ `667.4 MiB` File, `827.7 MiB` `PassMax`) & `KGen.StabilityUnique` (`847.7 MiB` `PassMax`) | **`~650–670 MiB`** | **`~800–885 MiB`** |

**Key quantitative takeaway:** By retiring `KGen`'s `SmallD_Bounds` (`934.6 MiB`) and `SmallD_T0Bounds` (`942.5 MiB`), isolating all polynomial arithmetic into `Init`-only `KGLow.Staircase_Arith` (`112.2 MiB` disk!), using a 15-line list insertion sort instead of `Mathlib.Data.Finset.Sort`, and keeping the entire Woodall stack (`#12–#15`) pure Mathlib without `KGen`/`Tutte`/`LineGraph` (`763.5 MiB` disk), **every single one of the `18` `KGLow` modules projects to `230–885 MiB` TOTAL `VmRSS` — at least `115 MiB` below the locked `1,000 MiB` ceiling!**

### 2.2 Binding `PLAN_KG_ERRATA.md` (`E1–E7`) Engineering Rules

Every source file and build script in `STRC6/kglow/` MUST enforce all seven errata verbatim:
1. **`E1` (Pure Signatures & Classical Isolation):** No `open scoped Classical` in public headline files (`Main_Parametric.lean`, `Main.lean`, `Sanity_HairyK.lean`, `K4_KST_N15.lean`, `Stability_Parametric.lean`, `StabilityUnique.lean`); internal classical proofs sit inside `section ClassicalBridge ... end ClassicalBridge` or local `let _ := Classical.decEq V`. `[DecidableEq V]` appears ONLY on `c2kfree_strongClique_stability*`.
2. **`E2` (Runner & Dual Telemetry):** `STRC6/kglow/tools/lean_build.py` and `replay.sh` MUST invoke `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` (never reading `/tmp/D6SAT/vmhwm.log` or touching `vmhwm_watch.py`). Poll `/proc/<lean_pid>/status` (`VmHWM`) and `smaps_rollup` (`Rss`, `Anonymous`, `File`) every `0.05 s`, and record `getrusage(RUSAGE_CHILDREN).ru_maxrss` per compile in an isolated `os.fork()`. The PASS metric is **`max(VmHWM, ru_maxrss) ≤ 1,000 MiB` TOTAL**, never `0` or `"?"`.
3. **`E3` (Leaf Bridge Split Fallback):** If any Tier-C module ever exceeds `1,000 MiB` after F1 splitting, decouple `LineGraph`/`Metric`/`Matching` out of `Main` into a leaf bridge (not expected since Tier C is already empirically `≤ 848 MiB`).
4. **`E4` (Zero `Mathlib.Tactic.*` Imports):** **ZERO** `Mathlib.Tactic.*` imports anywhere in `STRC6/kglow/src/` (neither public nor private; Gate V3 enforces `0` matches). All quadratic identities in `Staircase_Arith` and `LargeT_CPW` use explicit `Int.mul_add`/`add_mul`/`omega` decompositions (already written out explicitly in `PROOF_R1.md` §§3, 4, 7).
5. **`E5` (Signature & Anti-Vacuity Hygiene):** `SimpleGraph.fromEdgeSet (C : Set (Sym2 V))` in `c2kfree_strongClique_unique_extremal`; `hairyKDelta_attains_theoremR1` directly invokes `c2kfree_strongClique_le_maxDegree`; `AuditTypes.lean` instantiates every headline theorem with zero `open scoped Classical`.
6. **`E6` (Explicit Barrier Hypotheses):** `Staircase_Refute` takes `U.card + compHalfSum H U ≤ 2 * k - 1` and `compHalfSum H U ≤ k - 2` explicitly (discharged from `KGen.tutte_berge_exists_strongClique` at call sites).
7. **`E7` (Locked Memory Ceiling):** Every module MUST satisfy `max(VmHWM, ru_maxrss) ≤ 1,000 MiB`. If over `1,000 MiB`: apply Fallback F1 (sub-split to `≤ 200` LOC). The `2,000 MiB` exception is NEVER the builder's unilateral call — STOP with `"BLOCKED: memory <module> <numbers>"` and escalate to the coordinator. Never above `2,000 MiB`.

Every `.lean` file begins with `module`, followed by `public import ...`, `namespace KGLow`, and `@[expose] public section` (with `private lemma`/`private def` for internal helpers), and is compiled strictly sequentially with:
```text
/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600 \
  /home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean \
  -j1 -M 1400 -s 65536 -DElab.async=false \
  --setup=/tmp/KGLOW/setup/<Mod>.json \
  -R /workspace/research/STRC6/kglow/src \
  -o /tmp/KGLOW/olean/<ModPath>.olean <src>.lean
```

---

## 3. Read-Only `KGen` (#220) Reuse Policy & Recorded Versioned Diffs

### 3.1 Read-Only Import Closure of Frozen `STRC6/kgen/` (`21` Modules, Zero Edits!)

`STRC6/kgen/` is **strictly read-only** (Gate V3 verifies `cd /workspace/research/STRC6/kgen && sha256sum -c HASHES.sha256` passes `33 / 33`!). At build time (and in cold `replay.sh`), the builder compiles **only the exact `21` reused `KGen` modules** directly from frozen `/workspace/research/STRC6/kgen/src/` into a separate `/tmp` artifact directory `/tmp/KGLOW/kgen_olean/` (and `/tmp/KGLOW_AUDIT/kgen_olean/` during cold replay), passing `--extra-olean-dir /tmp/KGLOW/kgen_olean --extra-olean-dir /tmp/KGLOW/olean` and `--src-root /workspace/research/STRC6/kgen/src --src-root /workspace/research/STRC6/kglow/src` to `gen_setup.py`:

| Frozen `KGen` Module Group (Read-Only `.olean`s in `/tmp/KGLOW/kgen_olean`) | Count | Total LOC | Verified Cold `PassMax` (`VERIFY_KG.md`) | Exact Exports Used by `KGLow` |
|---|---:|---:|---:|---|
| `KGen.CCKP43M.{Defs_A,Defs_B,BipartitePath,Special_A,Special_B,PathLemma_A,PathLemma_B,Claims44_Helpers,Claim44,Claim45,Claim46_Sub1,Claim46_Sub2,Main}` | `13` | `3,960` | `819.3 MiB` | `IsStrongCliqueSet`, `strongAdj_iff_lineGraph_edist_le_two`, `list_to_isCycle`, `cckp_lemma43_card_le` |
| `KGen.Defs`, `KGen.TutteBergeEasy`, `KGen.TutteBerge`, `KGen.UnifiedAccounting` | `4` | `1,208` | `827.7 MiB` | `IsC2kFree`, `edgeInducedGraph`, `delGraph`, `compHalfSum`, `card_edgeFinset_delGraph_eq_sum_components`, `delGraph_edges_zero_of_compHalfSum_zero`, `tutte_berge_exists_strongClique`, `extNbrs`, `inducedEdges`, `card_filter_avoid_U_le`, `card_edgeFinset_le_of_decomp` |
| `KGen.CycleInterp_Perm`, `KGen.CycleInterp_Main`, `KGen.HamAvg` | `3` | `1,049` | `783.9 MiB` | `succMod`, `SimpleCycle`, `cycWt`, `hamWt`, `even_weight_cycle_interpolation`, `weighted_cycle_ham_avg`, `sum_erase_weight_adj2` |
| `KGen.Step5Bipartite` | `1` | `286` | `795.1 MiB` | `complete_bipartite_isCycle_two_mul` (used by `KGLow.K4_KST_N15` to rule out `K_{4, 4}` in `C_8`-free graphs!) |
| **Total Read-Only `KGen` Closure** | **`21`** | **`6,503`** | **`827.7 MiB`** | **ZERO edits to `STRC6/kgen`; `12` retired `KGen` modules (`SmallD_*`, `LargeD_Step3`, `Main`, `Sanity_HairyK`, `Stability*`) are NOT built!** |

### 3.2 Versioned `KGLow` Adaptations of Modified `KGen` Files (`3` Modules, Recorded in `PORT_DIFF_LOG.md`)

Because `KGen.Sanity_HairyK`, `KGen.Stability`, and `KGen.StabilityUnique` hardcode `KGen.Main` (`5 * k - 2` / `5 * k - 1`), any modified `KGen` file is created as a **new versioned `KGLow` module** with an explicit diff recorded in `STRC6/kglow/PORT_DIFF_LOG.md` and checked by `tools/check_port_diff.py`:

| Frozen `KGen` Origin | New Versioned `KGLow` Module | Exact Recorded Diff Tags |
|---|---|---|
| `kgen/src/KGen/Sanity_HairyK.lean` (`346` LOC) | `KGLow.Sanity_HairyK` (`~360` LOC) | `D-MOD` (`KGen.Main` $\to$ `KGLow.Main`), `D-NS` (`KGen` $\to$ `KGLow`), `D-THRESH` (`5 * k - 2` $\to$ `threshR1 k` in `hairyKDelta_attains_theoremR1`, `empty_graph_nonvacuity`, and boundary witnesses `k=3,Δ=10`, `k=4,Δ=14`, `k=8,Δ=30`, `k=9,Δ=34`, `k=10,Δ=40`). Lines 1–292 (`hairyKDelta`, `hairyKDelta_sharp`) are **byte-identical** modulo `D-NS`! |
| `kgen/src/KGen/Stability.lean` (`224` LOC) | `KGLow.Stability_Parametric` (`~230` LOC) | `D-MOD` (`KGen.Main` $\to$ `KGLow.Main_Parametric`, `KGLow.K4_KST_N15`), `D-NS`, `D-THRESH` (`5 * k - 1` $\to$ `threshR1 k + 1`, `largeD_bound_slack` $\to$ `largeT_cpw_bound_slack`, `smallD_extremal_structure` $\to$ `smallT_extremal_structure`, plus `c8free_strongClique_stability_d15`). Core helpers (`list_isChain_of_nodup_clique`, `stability_nbrs_bound`, `stability_non_core_deg_le_one`) are **byte-identical**! |
| `kgen/src/KGen/StabilityUnique.lean` (`369` LOC) | `KGLow.StabilityUnique` (`~365` LOC) | `D-MOD` (`KGen.Stability` $\to$ `KGLow.Stability_Parametric`, `KGLow.Main`, `KGLow.Sanity_HairyK`), `D-NS`, `D-THRESH` (`5 * k - 1` $\to$ `threshR1 k + 1`, plugging `woodall_thm4_c2kfree` into `c2kfree_strongClique_stability_of_woodall`, plus `unique_4k_sub_1` and `c8free_strongClique_unique_d15`). `iso_hairyKDelta_of_structure` (`L166–L343`, 178 lines) is **byte-identical** modulo `hΔ : 2 * k - 1 ≤ Δ`! |

---

## 4. Complete Module Specification (`18` New/Versioned Modules), Acyclic DAG, and Compile Order

### 4.1 Acyclic Dependency DAG (`STRC6/kglow/src/KGLow/`)

```text
  [READ-ONLY PREBUILT CLOSURE (/tmp/KGLOW/kgen_olean): 21 frozen KGen modules, peak 827.7 MiB]
    KGen.CCKP43M.* [13] ─► KGen.Defs ─► KGen.TutteBergeEasy ─► KGen.TutteBerge ─► KGen.UnifiedAccounting
                                 └─► KGen.Step5Bipartite
    KGen.CycleInterp_Perm ─┬─► KGen.CycleInterp_Main
                           └─► KGen.HamAvg

  ====================================================================================================
  [MILESTONE M2 — PURE MATHLIB WOODALL STACK (4 modules, ZERO KGen imports! Built FIRST in Gate 0A!)]
    KGLow.Woodall_Bondy (Tier B: 761.8 MiB)
      ├──► KGLow.Woodall_ExtDeg (Tier B: 761.8 MiB) ────────────────────┐
      └──► KGLow.Woodall_Vine   (Tier B+: 763.1 MiB, + Conn.Connected) ─┴─► KGLow.Woodall_Thm4
                                                                            (Tier B+: 763.5 MiB)
  ====================================================================================================
  [MILESTONE M1 — NO-3T + STAIRCASE + CPW ENGINE + UNCONDITIONAL k=4 (11 modules)]
    KGLow.Staircase_Arith (Tier A: Init ONLY, 112.2 MiB!) ─────────────────────────┐
    KGen.Defs ──► KGLow.Step5Bipartite_Sharp ──────────────────────┐               │
    KGen.UnifiedAccounting ──► KGLow.No3T_Accounting ──────────────┼─► KGLow.Staircase_Realize
       │                                                           │     (+ KGen.CycleInterp_Main)
       ├──► KGLow.CliquePaddedWoodall ──► KGLow.LargeT_CPW ────┐   │               │
       │                                                       │   │               ▼
       │                                                       │   └──────► KGLow.Staircase_Refute
       │                                                       │              (+ KGen.HamAvg)
       │                                                       ▼                   │
       │                                             KGLow.Main_Parametric ◄───────┤
       │                                                       │                   │
    KGLow.K4_P7Free (Tier B: 761.8 MiB, pure Mathlib!)         │                   │
       └──────────────► KGLow.K4_KST_N15 (+ KGen.Step5Bipartite, Staircase_Refute) │
                               │                               │                   │
                               └──────────────┬────────────────┘                   │
                                              ▼                                    │
                                   KGLow.Stability_Parametric ◄────────────────────┘
  ====================================================================================================
  [UNCONDITIONAL HEADLINES, SHARPNESS & UNIQUENESS (3 modules, wiring M1 + M2)]
    KGLow.Main_Parametric + KGLow.Woodall_Thm4 (+ KGLow.K4_KST_N15) ──► KGLow.Main
                                                                           ├──► KGLow.Sanity_HairyK
                                                                           │           │
    KGLow.Stability_Parametric ────────────────────────────────────────────┴───────────┴──► KGLow.StabilityUnique
```

*(Strictly acyclic DAG: every edge points strictly forward in build order! Notice also the clean decoupling: `Woodall_*` has ZERO dependency on M1 or `KGen`, and M1 has ZERO dependency on `Woodall_*`!)*

### 4.2 Per-Module Specification & Exact Sequential Compile Order (`#1–#18`, After `21` Read-Only `KGen` Modules)

Note: In **Gate 0A**, the builder compiles `#1–#4` (`Woodall_*`, the riskiest stack) and the `21` read-only `KGen` modules **FIRST**, then builds `#5–#15` (M1) and `#16–#18` (final unconditional assembly). In full cold `replay.sh`, the sequential order is `KGen[1..21]` followed by `KGLow[#1..#18]`:

| Order | Milestone | Module (`KGLow.*`) | Direct `public import`s | Core Contents / Exports (`PROOF_R1.md` Ref) | Est. LOC | Disk Closure (MiB) | Est. `RssAnon` (MiB) | Est. Total `VmRSS` (MiB) |
|---:|:---:|---|---|---|---:|---:|---:|---:|
| **1** | **M2** *(Gate 0A)* | `KGLow.Woodall_Bondy` | `SimpleGraph.{Basic,Finite,DegreeSum,Paths}`, `Algebra.Order.BigOperators.Group.Finset` *(NO `KGen`!)* | Self-contained `listToCycle`, `floor_sq_div_four_sub_half`, **Lemma W1** (`bondy_pancyclic_of_hamiltonian`: 2-opt $C_{n-1}$ + pigeonhole chords) (§2.2) | `~240` | `761.8` | `150–195` | **`770–830`** |
| **2** | **M2** *(Gate 0A)* | `KGLow.Woodall_ExtDeg` | `KGLow.Woodall_Bondy` | Longest path in `F[R]`, cyclic gap sum on `A ∪ B ⊆ Z/cZ`, **Lemma W2** (`exists_deg_le_half_outside_longest_cycle`), **Cor. W3** (`pancyclic_le_cycle_of_edges_gt`) (§2.3–2.4) | `~290` | `761.8` | `165–215` | **`785–850`** |
| **3** | **M2** *(Gate 0A ★)* | `KGLow.Woodall_Vine` | `KGLow.Woodall_Bondy`, `SimpleGraph.Connectivity.Connected` | `IsTwoConnected`, `PPath`, `IsVine`, **Sublemma W4.0** (`exists_fan_path`), **Lemma W4** (`two_connected_path_endpoint_cycle`: Case B 8-line min-gap 2-opt + Case A min-length vine & alternating paths $\Pi_1, \Pi_2$) (§2.5) | `~330` | `763.1` | `180–245` | **`800–885`** |
| **4** | **M2** *(Gate 0A)* | `KGLow.Woodall_Thm4` | `KGLow.Woodall_ExtDeg`, `KGLow.Woodall_Vine`, `SimpleGraph.Connectivity.Finite` | **Cor. W5** (`dirac_two_connected_cycle`), **Thm. W6** (`erdos_gallai_cycle_edges_le`), **Thm. W7** (`woodall_thm4_cycles`), **Cor. W0** (`woodall_thm4_c2kfree`) (§2.6) | `~230` | `763.5` | `160–210` | **`780–850`** |
| **5** | **M1** | `KGLow.Staircase_Arith` | `Init` *(ZERO Mathlib, ZERO `SimpleGraph`!)* | `threshR1`, `four_mul_sub_two_le_threshR1`, `threshR1_le_max`, **Lemmas 7.1, 7.3, 7.4** (all exact SOS & concavity identities for $3 \le k \le 8$, $k = 9$, $k \ge 10$), `b0_ham_margin`, `stability_shift_ge` (§§1.1, 7) | `~230` | **`112.2`** | `135–195` | **`230–305`** |
| **6** | **M1** | `KGLow.Step5Bipartite_Sharp` | `KGen.Defs`, `KGen.CCKP43M.Defs_B` | Alternating $(u, a_1, b_1, v, b_2, \dots, a_{k-1})$ cycle builder, **Lemma 5.1** (`strongClique_bipartite_cut_le_sharp`, `common_neighbors_ge_of_nonadj_sharp`: cut $\le k - 2$) (§5.1) | `~185` | `787.6` | `145–180` | **`795–840`** |
| **7** | **M1** | `KGLow.No3T_Accounting` | `KGen.UnifiedAccounting` | `extGNbrs`, `degInU`, `slackE`, `scoreF`, `complEdges`, **Lemma 5.2(1)–(3)** (`card_extNbrs_add_scoreF_eq`, `no3T_master_ineq`, `no3T_subset_compl_bound`) (§5.2) | `~230` | `787.7` | `160–205` | **`815–870`** |
| **8** | **M1** | `KGLow.Staircase_Realize` | `KGLow.Step5Bipartite_Sharp`, `KGLow.No3T_Accounting`, `KGen.CycleInterp_Main` | Pure 15-line `sortByKey`, `IsStaircaseValid`, degree-$\le 2$ bound `κ(e_t) ≤ m - 1 - t/2`, greedy distinct subdivision, **Lemma 6.1** (`c2k_of_staircase_simpleCycle_2k`) (§6.1) | `~255` | `788.0` | `160–210` | **`815–875`** |
| **9** | **M1** | `KGLow.Staircase_Refute` | `KGLow.Staircase_Realize`, `KGLow.Staircase_Arith`, `KGen.HamAvg` | **Lemma 6.2** (`exists_simpleCycle_2k_of_strict_avg`), maximal prefix `Nat.findGreatest`, wires Lemmas 7.1–7.4 for **both** Mode A1 (`smallT_refute`) and Mode Stab (`smallT_extremal_structure`) (§§6.2, 7.2) | `~245` | `788.0` | `165–215` | **`820–880`** |
| **10** | **M1** | `KGLow.CliquePaddedWoodall` | `KGen.UnifiedAccounting`, `Mathlib.Data.Fintype.Sum` | `WoodallThm4Prop`, `hCPW`, 1-vertex clique gluing `padCliqueGraph` + $C_{2k}$-freeness (**Lemma 3.1**), 4-case superadditivity (**Lemma 3.2**), `card_delGraph_edges_le_hCPW` (**Cor. 3.3**) (§3) | `~260` | `787.7` | `165–210` | **`820–875`** |
| **11** | **M1** | `KGLow.LargeT_CPW` | `KGLow.CliquePaddedWoodall` | Exact factorization `(2T - (2k - 3))(T - (k - 1)) ≥ 0`, **Prop. 4.1** (`largeT_cpw_bound_slack`, `largeT_cpw_bound`) (§4) | `~130` | `787.7` | `140–175` | **`795–840`** |
| **12** | **M1** | `KGLow.Main_Parametric` | `KGLow.LargeT_CPW`, `KGLow.Staircase_Refute` | Pure-Mathlib **M1 Headline A** (`c2kfree_strongClique_le_of_woodall`, `_4k_sub_2_of_woodall`, `_maxDegree_of_woodall`, `_fin_of_woodall`) (§7.5) | `~110` | `788.0` | `135–170` | **`790–840`** |
| **13** | **M1** | `KGLow.K4_P7Free` | `SimpleGraph.{Basic,Finite,DegreeSum,Paths}`, `Algebra.Order.BigOperators.Group.Finset` *(NO `KGen`, NO Woodall!)* | **Lemma 9.2** (`two_mul_card_edges_le_of_no_path`: 12-line elementary $P_\ell$-free bound) and **Cor. 9.3(1)** (`c8free_n_le_15_edges_le_75`) (§9.2) | `~170` | `761.8` | `145–185` | **`765–825`** |
| **14** | **M1** | `KGLow.K4_KST_N15` | `KGLow.K4_P7Free`, `KGLow.Staircase_Refute`, `KGen.Step5Bipartite`, `Mathlib.Data.Finset.Powerset` | **Lemma 9.1** (discrete-tangent $K_{4, 4}$-free KST `h_K4`), superadditivity, `largeT_k4_bound_slack`, **unconditional M1 Headline C** (`c8free_strongClique_le_d14`, `_maxDegree`) (§9.1, §9.2) | `~235` | `788.0` | `165–210` | **`820–875`** |
| **15** | **M1** | `KGLow.Stability_Parametric` | `KGLow.Main_Parametric`, `KGLow.K4_KST_N15` | Versioned from `KGen.Stability`: `c2kfree_strongClique_stability_of_woodall` and unconditional `c8free_strongClique_stability_d15` (§8) | `~230` | `788.0` | `155–195` | **`810–860`** |
| **16** | **M2** | `KGLow.Main` | `KGLow.Main_Parametric`, `KGLow.Woodall_Thm4`, `KGLow.K4_KST_N15` | **UNCONDITIONAL pure-Mathlib Headlines**: `c2kfree_strongClique_le`, `_4k_sub_2`, `_max_form`, `_maxDegree`, `_fin`, plus `c8free_strongClique_le_d14` (§§1.2, 7.5) | `~125` | `788.0` | `140–175` | **`795–845`** |
| **17** | **M2** | `KGLow.Sanity_HairyK` | `KGLow.Main`, `KGen.CCKP43M.Defs_B` | Versioned from `KGen.Sanity_HairyK`: `hairyKDelta`, `hairyKDelta_sharp`, `hairyKDelta_attains_theoremR1`, boundary witnesses (`k=3,4,8,9,10`), `empty_graph_nonvacuity` (§1.3) | `~360` | `788.0` | `165–210` | **`820–875`** |
| **18** | **M2** | `KGLow.StabilityUnique` | `KGLow.Main`, `KGLow.Stability_Parametric`, `KGLow.Sanity_HairyK` | Versioned from `KGen.StabilityUnique`: **UNCONDITIONAL** `c2kfree_strongClique_stability`, `c2kfree_strongClique_unique_extremal`, `_unique_4k_sub_1`, `c8free_strongClique_unique_d15` (§8) | `~365` | `788.0` | `175–220` | **`830–885`** |
| **Total** | **M1 + M2** | **`18` modules** *(+ `21` read-only `KGen`)* | `100%` `module` + `--setup`, **ZERO `Mathlib.Tactic.*`** | **Unconditional Theorem R1 + Corollaries + Sharpness + Stability/Uniqueness + Woodall 1972 Thm 4** | **`~4,220`** *(`~3,265` new + `~955` versioned)* | **`112.2–788.0`** | **`≤ 245`** | **`230–885 ≤ 1,000`** |

---

## 5. Detailed Proof Engineering & Verified Pinned Mathlib `0df444a3` APIs (`#1–#18`)

### 5.1 Verified Pinned Mathlib `0df444a3` Declarations Used by New Modules

Verified directly against `/workspace/conjectures/formal-conjectures/.lake/packages/mathlib/Mathlib/`:
- `Combinatorics/SimpleGraph/Paths.lean`: `SimpleGraph.Walk.toPath` (`L866`), `Walk.IsPath` (`L39`), `Walk.IsCycle` (`L39`).
- `Combinatorics/SimpleGraph/Connectivity/Connected.lean`: `SimpleGraph.Connected` (`L314`), `SimpleGraph.Reachable` (`L52`).
- `Combinatorics/SimpleGraph/Connectivity/Finite.lean`: finite connectivity / component cardinality helpers (`L9`).
- `Combinatorics/SimpleGraph/Finite.lean`: `SimpleGraph.neighborFinset` (`L21`), `SimpleGraph.card_edgeFinset_le_card_choose_two` (`L144`), `SimpleGraph.degree_le_maxDegree`.
- `Combinatorics/SimpleGraph/DegreeSum.lean`: `SimpleGraph.sum_degrees_eq_twice_card_edges` (`L22`).
- `Data/Finset/Powerset.lean`: `Finset.powersetCard` (`L193`), `Finset.mem_powersetCard` (`L199`), `Finset.card_powersetCard` (`L212`) — used ONLY in `KGLow.K4_KST_N15` for $K_{4, 4}$-free KST.
- **Avoided:** `Mathlib.Data.Finset.Sort` (replaced by a 15-line pure `List` insertion sort `sortByKey`, avoiding `IsAntisymm` tie-breaking on `f : V → ℕ` and `κ : Fin L → ℕ`!) and ALL `Mathlib.Tactic.*` imports (zero occurrences, `E4b`).

### 5.2 Module-by-Module Implementation Notes

1. **`KGLow.Woodall_Bondy` (`#1`, `~240` LOC, Tier B `761.8 MiB`):**
   - Represent cycles uniformly via vertex lists `L : List W` satisfying `3 ≤ L.length ∧ L.Nodup ∧ L.IsChain F.Adj ∧ F.Adj (L.getLast _) (L.head _)`, converting directly to `∃ u (p : F.Walk u u), p.IsCycle ∧ p.length = L.length` via a self-contained ~40-line `listToCycle` helper (identical algorithm to `KGen.CCKP43M.list_to_isCycle`, avoiding any `KGen` import so `Woodall_*` stays pure Mathlib!).
   - Represent the Hamiltonian cycle in Lemma W1 via a bijection `e : Fin n ≃ W` with `∀ i : Fin n, F.Adj (e i) (e (succFin n hn i))` (from `p.getVert` on `p.IsCycle ∧ p.length = n`).
   - Step 1 (2-opt $C_{n-1}$): for fixed `j : Fin n`, define `A_j` and `B_j` as `Finset (Fin n)`, prove `Disjoint (A_j.image (succFin n hn)) B_j` by case split on `i ∈ {j, j+1, j+2, j-1}` vs interior (building the explicit reversed-arc list for $C_{n-1}$), sum over `j : Fin n` via `SimpleGraph.sum_degrees_eq_twice_card_edges`.
   - Step 2 (omitted vertex `w`): prove `floor_sq_div_four_sub_half (n : ℕ) : n * n / 4 - n / 2 = (n - 1) * (n - 1) / 4` by `rcases Nat.even_or_odd n` + `omega`. In Case 2a, apply strong induction (`Nat.strongRecOn`) on `F.induce {x | x ≠ w}` (transferring `Fintype.card` via `Fintype.card_subtype_compl`). In Case 2b, pigeonhole `S ∩ S.image (· + r)` on `Fin (n - 1)` directly via `Finset.card_union_le` + `Finset.card_le_univ`!

2. **`KGLow.Woodall_ExtDeg` (`#2`, `~290` LOC, Tier B `761.8 MiB`):**
   - Pick a longest cycle `C` via `Nat.findGreatest (fun c => ∃ L : List W, IsCycleList F L ∧ L.length = c) (Fintype.card W)` (zero `Fintype` on lists needed — same pro-tip as `KGen.CycleInterp_Main`!).
   - Pick a longest simple path `P` in `R := {x | x ∉ C}` via `Nat.findGreatest (fun p => ∃ L : List W, IsPathListIn F R L ∧ L.length = p) R.card`.
   - Fact 3 (`d_R(w_1) + 1 ≤ c`): take `k_1 := Finset.max'` of `{i : Fin p | F.Adj w_1 (P[i])}`, build `P.take (k_1 + 1)` as a cycle of length `k_1 + 1 ≤ c`.
   - Cyclic gap sum on `S := A ∪ B ⊆ Fin c`: sort `S` as a strictly increasing list `0 ≤ i_0 < ... < i_{s-1} < c` using pure `List` insertion sort (or `Finset.univ.filter`), prove telescoping `∑ g_t = c` by induction on `s ≥ 2`, prove `g_t ≥ 2` and cross-gap `g_t ≥ p + 1` by explicit list splicing on `C` + `P`, and close `q = 0, q = 1, q ≥ 2` by `omega` + `Nat.mul_le_mul`!
   - Corollary W3 (`pancyclic_le_cycle_of_edges_gt`): 25-line strong induction on `n = Fintype.card W`, calling Lemma W1 when `c = n` and deleting low-degree `x ∈ R` (Lemma W2) when `c < n`.

3. **`KGLow.Woodall_Vine` (`#3`, `~330` LOC, Tier B+ `763.1 MiB` — ★ RISKIEST MODULE ★):**
   - Define `IsTwoConnected (F : SimpleGraph W) : Prop := 3 ≤ Fintype.card W ∧ F.Connected ∧ ∀ v : W, (F.induce {x : W | x ≠ v}).Connected`.
   - Represent a `PPath F P` as a structure carrying `a b : ℕ`, `hab : a < b`, `hb : b < P.length`, `Q : List W`, `hQ_nd : Q.Nodup`, `hQ_ch : Q.IsChain F.Adj`, `hQ_head : Q.head? = some P[a]`, `hQ_last : Q.getLast? = some P[b]`, and `hQ_int : ∀ z ∈ Q, z ∈ P → z = P[a] ∨ z = P[b]`.
   - **Sublemma W4.0 (`exists_fan_path`, ~45 LOC):** 0-indexed `Q := (P_seg.take (a + 1)).reverse ++ P_seg.drop x` where `x` is `Finset.min'` of `{i ∈ S | a < i}`. Prove `Q.Nodup`, `Q.IsChain`, and `S.card + 1 ≤ Q.length` via `Finset.card_le_card` injection into `Q.toFinset`.
   - **Case B ($\ell < r$, ~65 LOC):** Direct `by_cases` on `∃ k ∈ S2, k + 1 ∈ S1` (2-opt cycle of length `p`), else pick `(j, i)` minimizing `i - j` via `Finset.exists_min_image` on `(S2 ×ˢ S1).filter (fun p => p.1 < p.2)`, bound `S1.card + S2.card` against `Finset.Ico 1 p \ Finset.Ico (j + 2) i`, and construct `P.take (j + 1) ++ (P.drop i).reverse`!
   - **Case A ($r \le \ell$, ~200 LOC):**
     - *Vine existence:* Maximize `b*` via `Nat.findGreatest` over indices `b ∈ [r, p - 1]` reachable by a vine; if `b* ≤ ℓ`, `h2conn.2.2 P[b*]` gives a `Walk` in `F - P[b*]` from `P[0]` to `P[p-1]`, convert via `Walk.toPath` to a `Nodup` vertex list `W`, trim at `m_2 := min{s | W[s] ∈ P[b*+1..p-1]}` and `m_1 := max{s < m_2 | W[s] ∈ P[0..b*-1]}` to extract a `PPath` crossing `b*`, contradicting maximality of `b*`.
     - *Minimal vine via `Nat.find`:* Choose minimum length `t ≥ 1` via `Nat.find`; derive properties (i)–(iv) (`b_s ≤ a_{s+2}`, `r ≤ a_2`, `b_{t-1} ≤ ℓ`, `a_s < a_{s+1}`, `b_s < b_{s+1}`, pairwise internal disjointness using `Walk.toPath` on the merged walk `Q_s[..w] ++ Q_{s'}[w..]`).
     - *Alternating paths $\Pi_1, \Pi_2$ & gluing:* Build `oddVinePath` and `evenVinePath` cleanly by recursion on step index `idx` (stepping by `+2`), proving index bounds (`∀ z ∈ Π_1 ∩ P, ...` and `∀ z ∈ Π_2 ∩ P, ...` lie in strictly interleaved intervals) so `Nodup` of the final glued cycle (`Q_L ++ Π_2 ++ Q_R ++ Π_1.reverse` or parity variant) reduces to pure `omega` interval disjointness!
   - *(Pre-planned F1 split trigger: if `Woodall_Vine` exceeds `340` LOC or `920 MiB` in Gate 0A, split cleanly into `Woodall_VineCore` [~180 LOC: Fan-Path + Case B + vine existence/minimality] and `Woodall_VineGlue` [~160 LOC: alternating paths $\Pi_1, \Pi_2$ + Lemma W4].)*

4. **`KGLow.Woodall_Thm4` (`#4`, `~230` LOC, Tier B+ `763.5 MiB`):**
   - **Corollary W5 (`dirac_two_connected_cycle`, ~45 LOC):** Longest simple path `P` via `Nat.findGreatest`, apply Lemma W4, if `c = p < n` use `F.Connected` to find an edge from `V \ V(C)` to `V(C)` and extend `P` to length `p + 1`, contradiction.
   - **Theorem W6 (`erdos_gallai_cycle_edges_le`, ~115 LOC):** `Nat.strongRecOn` on `n = Fintype.card W`.
     - If `¬ F.Connected`: pick `u, v` with `¬ F.Reachable u v`, split `V` into `V₁ := {x | F.Reachable u x}` and `V₂ := V₁ᶜ`, prove `F.edgeFinset.card = (F.induce V₁).edgeFinset.card + (F.induce V₂).edgeFinset.card` (zero cross-edges!).
     - If `∃ v, ¬ (F.induce {x | x ≠ v}).Connected`: split `V \ {v}` into `V₁, V₂` with zero cross-edges, induce on `V₁ ∪ {v}` and `V₂ ∪ {v}`, prove exact disjoint edge-partition `|E(F)| = |E(F₁)| + |E(F₂)|` and `n₁ + n₂ = n + 1`!
     - If `∃ v, 2 * F.degree v ≤ d - 1`: delete `v`, apply IH to `F - v`.
     - Otherwise `IsTwoConnected F` and `∀ v, (d + 1) / 2 ≤ F.degree v`: apply Corollary W5!
   - **Theorem W7 (`woodall_thm4_cycles`, ~40 LOC)** & **Corollary W0 (`woodall_thm4_c2kfree`, ~25 LOC)**: 1-step arithmetic `(d - 1) * (n - 1) ≤ 2 * (n * n / 4)` + Theorem W6 + Corollary W3!

5. **`KGLow.Staircase_Arith` (`#5`, `~230` LOC, Tier A `112.2 MiB` — `Init` ONLY!):**
   - Pure `ℕ`/`ℤ` algebra with ZERO `Mathlib.Tactic.*` (`E4b`), using the exact polynomial identities proved in `PROOF_R1.md` §§7.1–7.4 (`Int.mul_add`/`Int.add_mul`/`Int.mul_comm`/`Int.mul_assoc`/`omega`, identical style to `KGen.LargeD_Step3.int_largeD_identity`).
   - Because `Staircase_Arith` imports ONLY `Init` (`112.2 MiB` disk), even `230` LOC of explicit `Int` expansions compiles in `~2 s` at `~250–300 MiB` VmRSS!

6. **`KGLow.Step5Bipartite_Sharp` (`#6`, `~185` LOC), `KGLow.No3T_Accounting` (`#7`, `~230` LOC), `KGLow.Staircase_Realize` (`#8`, `~255` LOC), `KGLow.Staircase_Refute` (`#9`, `~245` LOC):**
   - `Step5Bipartite_Sharp`: adapts `KGen.Step5Bipartite`'s `altZip` helper to `[u, a 0, b 0, v] ++ altTail (k - 2) a b`, calling `KGen.CCKP43M.list_to_isCycle`.
   - `No3T_Accounting`: reuses `KGen.extNbrs`, `KGen.inducedEdges`, `KGen.card_filter_avoid_U_le`, proving Lemma 5.2(1)–(3) via `Finset.card_filter_add_card_filter_not` and `Finset.sum_add_distrib`.
   - `Staircase_Realize`: includes 15-line `sortByKey` (pure list insertion sort), proves Claim 1 by double counting `{s ≤ t}` against `T_q`, Claims 2–3 by induction on `t < r`, and Claim 4 by reusing the `expandSeg` pattern from `KGen.SmallD_Realize` + `KGen.CCKP43M.list_to_isCycle`.
   - `Staircase_Refute`: proves Lemma 6.2 in 25 lines from `KGen.weighted_cycle_ham_avg` + `KGen.sum_erase_weight_adj2` + `KGen.even_weight_cycle_interpolation`; sorts `U.toList` with `sortByKey (scoreF ...)`, finds maximal `m := Nat.findGreatest (IsStaircasePrefix ...) U.card`, dispatches `b = 0` vs `b ≥ 1`, `m ≤ 2` vs `m ≥ 3` to `Staircase_Arith` + `Staircase_Realize`.

7. **`KGLow.CliquePaddedWoodall` (`#10`, `~260` LOC) & `KGLow.LargeT_CPW` (`#11`, `~130` LOC):**
   - `padCliqueGraph (K : SimpleGraph W) (v₀ : W) (r : ℕ) : SimpleGraph (W ⊕ Fin r)` (just like `KGen.TutteBerge.apexJoin`, except `Sum.inl v` connects to `Sum.inr a` iff `v = v₀`!).
   - Cut-vertex $C_{2k}$-freeness proof: on `p.IsCycle` with `p.length = 2 * k`, if `p` visits both `Sum.inl v` ($v \neq v_0$) and `Sum.inr a`, rotate `p` to start at `Sum.inl v`, split `p.support` before and after `Sum.inr a`, locate `Sum.inl v₀` in both disjoint arcs via first-exit / last-entry index, contradicting `p.support.tail.Nodup`!
   - `LargeT_CPW`: exact 10-line integer identity `(2T - (2k - 3))(T - (k - 1)) ≥ 0` mirroring `KGen.LargeD_Step3` (`~130` LOC).

8. **`KGLow.K4_P7Free` (`#13`, `~170` LOC, Tier B) & `KGLow.K4_KST_N15` (`#14`, `~235` LOC, Tier C):**
   - `K4_P7Free`: strong induction on `n = Fintype.card W` proving `two_mul_card_edges_le_of_no_path` (Lemma 9.2, 12-line proof!), then `c8free_n_le_15_edges_le_75` (split `∀ v, deg v ≤ 10` vs `∃ v, 11 ≤ deg v`, inducing `P_7`-free on `neighborFinset v`).
   - `K4_KST_N15`: double-count `(v, S)` with `S ∈ (K.neighborFinset v).powersetCard 4`, bound `|N_K(S)| ≤ 3` via `KGen.complete_bipartite_isCycle_two_mul` at `k = 4`, apply the three explicit discrete tangent bounds `d.choose 4 + c₀ ≥ c₁ * d` (`(35, 210)`, `(56, 378)`, `(84, 630)` proved by 5-line induction on `d ≥ d₀` + finite check for `d < d₀`!), combine with `c8free_n_le_15_edges_le_75` and `Staircase_Refute` at `k = 4` to export unconditional `c8free_strongClique_le_d14`!

9. **`KGLow.Main_Parametric` (`#12`), `KGLow.Stability_Parametric` (`#15`), `KGLow.Main` (`#16`), `KGLow.Sanity_HairyK` (`#17`), `KGLow.StabilityUnique` (`#18`):**
   - Pure-Mathlib wrappers matching `KGen` `E1`/`E5` verbatim, with recorded diffs in `STRC6/kglow/PORT_DIFF_LOG.md`.

---

## 6. Mandatory Gate 0A Calibration, Build Protocol, and Verification Gates (`V1–V6`)

### 6.1 Gate 0A: Build the Riskiest Stack (`Woodall_*`) + Frozen `KGen` Closure FIRST and Measure!

Before building the M1 engine (`#5–#15`), execute **Gate 0A** to empirically retire the two highest-risk items (1: formalizing Woodall Thm 4 under `≤ 1,000 MiB`, and 2: read-only `KGen` `.olean` import closure mechanics):

1. **Tooling setup (`STRC6/kglow/tools/`):** Copy `STRC6/kgen/tools/{gen_setup.py,lean_build.py}` into `STRC6/kglow/tools/` (pointing `OUT=/tmp/KGLOW/olean`, `KGEN_OUT=/tmp/KGLOW/kgen_olean`, `SETUP=/tmp/KGLOW/setup`, `PROGRESS=STRC6/kglow/BUILD_PROGRESS.md`, `RUNNER=/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600`), keeping `STRC6/kgen/` 100% untouched.
2. **Gate 0A-1 (Frozen `KGen` 21-Module Read-Only Closure):**
   - Run `cd /workspace/research/STRC6/kgen && sha256sum -c HASHES.sha256` (assert 100% PASS).
   - Compile the exact `21` reused `KGen` modules directly from frozen `/workspace/research/STRC6/kgen/src/` into `/tmp/KGLOW/kgen_olean/` via `run_low_lean_candidate_v3.sh 600`, asserting `21 / 21` `.olean` hashes match `STRC6/kgen/OLEAN_HASHES_build.sha256` bit-for-bit and `max(VmHWM, ru_maxrss) ≤ 900 MiB` (expected peak `~828 MiB`).
3. **Gate 0A-2 (Riskiest Stack — Woodall `W1–W7`: `#1 Woodall_Bondy → #2 Woodall_ExtDeg → #3 Woodall_Vine → #4 Woodall_Thm4`):**
   - Implement and compile `#1–#4` sequentially into `/tmp/KGLOW/olean/`, recording `VmHWM`, `ru_maxrss`, `PassMax = max(VmHWM, ru_maxrss)`, `smaps(Rss, Anon, File)`, and wall time in `STRC6/kglow/BUILD_PROGRESS.md`.
   - Verify `#print axioms KGLow.woodall_thm4_cycles` and `KGLow.woodall_thm4_c2kfree` are strictly `⊆ {propext, Classical.choice, Quot.sound}`.

**Gate 0A Decision Criteria:**
- **PASS (`4 / 4` Woodall modules compile, `0` warnings, `max PassMax ≤ 950 MiB`, axioms clean, `21 / 21` `KGen` parity):** Proceed directly to M1 (`#5–#15`) and M2 assembly (`#16–#18`) for the **100% UNCONDITIONAL** deliverable!
- **TIGHT (`950 < PassMax ≤ 1,000 MiB` on `Woodall_Vine` or `Woodall_ExtDeg`):** Apply **Fallback F1** (split `Woodall_Vine` into `Woodall_VineCore` + `Woodall_VineGlue`, each `≤ 190` LOC, cutting `RssAnon` by `~60 MiB`) before continuing.
- **OVER `1,000 MiB` after F1 split:** STOP per `E7` with `"BLOCKED: memory <module> <numbers>"` and report to coordinator.
- **M2 Proof Blocker (if `Woodall_Vine` or `Woodall_Thm4` encounters an unexpected Lean bottleneck):** Immediately switch to the **M1 Fallback Deliverable** (§7.2): build `#5–#15` + M1-adapted `Sanity_HairyK` / `StabilityUnique` to ship the full parametric general-$k$ engine PLUS **unconditional pure-Mathlib $k = 4, \Delta \ge 14$** (and stability/uniqueness at $\Delta \ge 15$) with zero delay!

### 6.2 Verification Gates (`V1–V6`) for Build & Independent Verification

1. **Gate V1 — Cold Sequential Replay (`STRC6/kglow/replay.sh`):**
   - Starts from empty `/tmp/KGLOW_AUDIT/{kgen_olean,olean,setup}`.
   - Rebuilds all `21` frozen `KGen` modules from read-only `/workspace/research/STRC6/kgen/src/` into `/tmp/KGLOW_AUDIT/kgen_olean/`, asserting `21 / 21` bit-for-bit SHA-256 match against `STRC6/kgen/OLEAN_HASHES_build.sha256`.
   - Rebuilds all `18` `KGLow` modules in exact order `#1 → #18` via `run_low_lean_candidate_v3.sh 600` (`lean -j1 -M 1400 -s 65536 -DElab.async=false --setup=...`), asserting `rc = 0`, `0` errors/warnings, **`max(VmHWM, ru_maxrss) ≤ 1,000 MiB`** (`0` `OVER_1000MIB` hits) on `39 / 39` compiles, and `18 / 18` bit-for-bit `.olean` SHA-256 parity (`live == cold`) recorded in `STRC6/kglow/OLEAN_HASHES_build.sha256`.
2. **Gate V2 — Axiom Audit (`audit/CheckAxioms.lean`):**
   - `#print axioms` strictly `⊆ {propext, Classical.choice, Quot.sound}` on ALL key declarations:
     - `KGLow.bondy_pancyclic_of_hamiltonian`, `KGLow.exists_deg_le_half_outside_longest_cycle`, `KGLow.two_connected_path_endpoint_cycle`, `KGLow.dirac_two_connected_cycle`, `KGLow.erdos_gallai_cycle_edges_le`, `KGLow.woodall_thm4_cycles`, `KGLow.woodall_thm4_c2kfree`,
     - `KGLow.strongClique_bipartite_cut_le_sharp`, `KGLow.c2k_of_staircase_simpleCycle_2k`, `KGLow.largeT_cpw_bound_slack`, `KGLow.smallT_refute`,
     - **`KGLow.c2kfree_strongClique_le`**, **`KGLow.c2kfree_strongClique_le_4k_sub_2`**, **`KGLow.c2kfree_strongClique_le_max_form`**, **`KGLow.c2kfree_strongClique_le_maxDegree`**, **`KGLow.c2kfree_strongClique_le_fin`**,
     - **`KGLow.c8free_strongClique_le_d14`**, **`KGLow.c8free_strongClique_stability_d15`**, **`KGLow.c8free_strongClique_unique_d15`**,
     - **`KGLow.hairyKDelta_sharp`**, **`KGLow.hairyKDelta_attains_theoremR1`**, **`KGLow.boundary_k3_d10`**, **`KGLow.boundary_k4_d14`**, **`KGLow.boundary_k8_d30`**, **`KGLow.boundary_k9_d34`**, **`KGLow.boundary_k10_d40`**, **`KGLow.empty_graph_nonvacuity`**,
     - **`KGLow.c2kfree_strongClique_stability`**, **`KGLow.c2kfree_strongClique_unique_extremal`**, **`KGLow.c2kfree_strongClique_unique_4k_sub_1`**.
3. **Gate V3 — Hygiene, LOC Cap, Cleanliness & Frozen Upstream Integrity:**
   - Every `.lean` file in `STRC6/kglow/src/` has `≤ 395` LOC.
   - Comment-stripped regex scan across all `.lean` files in `STRC6/kglow/src/`:
     `\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|unsafe|partial|implemented_by|extern|csimp|opaque|debug)\b|^\s*set_option\b|^\s*local\s+instance\b|import\s+Mathlib\.Tactic|import\s+Mathlib$|#eval` $\implies$ **`0` matches**.
   - `find /workspace/research/STRC6/kglow -name '*.olean' -o -name '*.ir*' -o -name '*.setup.json'` $\implies$ **`0` files**.
   - Frozen upstream integrity: `cd /workspace/research/STRC6/kgen && sha256sum -c HASHES.sha256` $\implies$ **`33 / 33` OK**.
4. **Gate V4 — Automated Port-Diff Audit (`tools/check_port_diff.py`):**
   - Verifies the exact recorded diffs of `KGLow.{Sanity_HairyK,Stability_Parametric,StabilityUnique}` against frozen `KGen.{Sanity_HairyK,Stability,StabilityUnique}` in `STRC6/kglow/PORT_DIFF_LOG.md` (in particular byte-for-byte identity of `hairyKDelta` / `hairyKDelta_sharp` and `iso_hairyKDelta_of_structure`).
5. **Gate V5 — Independent Pure-Mathlib Type Audit (`audit/AuditTypes.lean`):**
   - Compiles with **ZERO `open Classical` / `open scoped Classical`** and instantiates every headline, corollary, sharpness, stability, and uniqueness signature verbatim (including `threshR1` transparently reduced on concrete `k = 3, 4, 8, 9, 10`).
6. **Gate V6 — Adversarial Tamper Suite (`T1–T6` in `/tmp/KGLOW_AUDIT/tamper/`):**
   - `T1`: Strengthen bound to `(2 * k - 1) * (Δ - k + 1) - 1` in `KGLow.Main` $\implies$ Lean rejects (`rc ≠ 0`), refuted by `hairyKDelta 3 10` (`40 > 39`).
   - `T2`: Lower `threshR1 k` to `4 * k - 3` in `LargeT_CPW` or `Main` $\implies$ Lean rejects (`rc ≠ 0`, `omega` fails on `Δ - (4 * k - 2)` tight at `T = k - 1`).
   - `T3`: Drop `hC2k` in `KGLow.Main` $\implies$ Lean rejects (`rc ≠ 0`), refuted by `⊤ : SimpleGraph (Fin 11)` (`maxDegree = 10`, `55 > 40`).
   - `T4`: Lower `4 * k - 3 ≤ card W` to `4 * k - 4 ≤ card W` in `Woodall_Thm4.woodall_thm4_c2kfree` $\implies$ Lean rejects (`rc ≠ 0`, `omega` fails since `(4k - 4 + 3) / 2 = 2k - 1 < 2k`).
   - `T5`: Inject `sorry` into a temp copy of `Woodall_Vine.lean` and rebuild `Woodall_Vine → Woodall_Thm4 → Main` $\implies$ caught by hygiene grep AND `#print axioms KGLow.c2kfree_strongClique_le` (`sorryAx`), proving `Main` genuinely depends on `Woodall_Vine`!
   - `T6`: Inject `sorry` into a temp copy of `K4_P7Free.lean` and rebuild `K4_P7Free → K4_KST_N15` $\implies$ caught by `#print axioms KGLow.c8free_strongClique_le_d14` (`sorryAx`), AND verify `c8free_strongClique_le_d14` has ZERO dependency on `Woodall_*`!

---

## 7. Risk Register, Concrete Fallbacks, and M1 Fallback Deliverable

### 7.1 Risk Register & Fallbacks

| # | Risk | Likelihood | Severity | Quantitative Trigger | Exact Mitigation / Fallback |
|---|---|---:|---:|---|---|
| **R1** | **`KGLow.Woodall_Vine` (`#3`) exceeds `395` LOC or `950 MiB` VmRSS** (most intricate list-splicing proof in M2) | Medium (`30%`) | High | Gate 0A-2 observes `LOC > 360` or `PassMax > 950 MiB` on `Woodall_Vine` | **Fallback F1 (Clean 2-Way Split):** Split into `KGLow.Woodall_VineCore` (`~180` LOC: `IsTwoConnected`, `PPath`, `exists_fan_path`, Case B min-gap 2-opt, Case A vine existence & minimal-vine properties (i)–(iv)) + `KGLow.Woodall_VineGlue` (`~160` LOC: alternating paths $\Pi_1, \Pi_2$, strict interval disjointness, Lemma W4 cycle assembly). Drops `RssAnon` by `~55–80 MiB` (`PassMax ≈ 800–830 MiB`). |
| **R2** | **Index-splicing / `Nodup` friction in `Woodall_Vine` alternating paths $\Pi_1, \Pi_2$** | Medium (`25%`) | Medium | Formalizing variable-length `t` vine paths stalls | Represent a vine as `List (PPath F P)` and define `oddPath` / `evenPath` recursively on `List` with an explicit index invariant `∀ z ∈ path, (z ∈ P → idx(z) ∈ UnionOfIntervals) ∧ (z ∉ P → z ∈ ⋃_{s odd/even} V_int(Q_s))`! Because odd and even `P`-intervals strictly interleave (`a₁ < r ≤ a₂ < b₁ ≤ ...`) and `Q_s` internal sets are pairwise disjoint, `List.nodup_append` reduces to 1-line `omega` on interval endpoints! |
| **R3** | **Any Tier-C module (`Staircase_Refute`, `CliquePaddedWoodall`, `K4_KST_N15`, `StabilityUnique`) approaches `950–1,000 MiB`** | Low (`10%`) | High | Live build observes `PassMax > 950 MiB` on any Tier-C module | **Fallback F1:** Sub-split offending module at natural section boundary into `≤ 200`-LOC pieces (`CliquePaddedWoodall` $\to$ `CPW_Gluing` + `CPW_Superadd`; `Staircase_Refute` $\to$ `Staircase_Ham` + `Staircase_Refute`; `K4_KST_N15` $\to$ `K4_KST` + `K4_Main`). If still `> 1,000 MiB`, STOP per `E7` (`"BLOCKED: memory <module> <numbers>"`). |
| **R4** | **Arithmetic expansion verbosity in `Staircase_Arith` (`#5`) without `ring`/`linarith`** (`E4b`) | Low (`15%`) | Low | Manual `Int.mul_add` proofs exceed `~300` LOC | Keep `Staircase_Arith` pure `Init` (`112.2 MiB` disk!) and split into `Staircase_Arith_Small` (`3 ≤ k ≤ 9`, `~140` LOC) + `Staircase_Arith_Large` (`k ≥ 10` + `m ≤ 2` + strict deficit, `~150` LOC). NEVER import `Mathlib.Tactic.*` (`E4b`). |
| **R5** | **M2 (`Woodall_*`) encounters an unresolvable formalization blocker within budget** | Low (`10%`) | High | Gate 0A-2 fails to close `Woodall_Thm4` cleanly | **Fallback F2 (M1 Deliverable — §7.2):** Ship Milestone M1 completely (`#5–#15` + M1-adapted `Sanity_HairyK_M1` & `StabilityUnique_M1`), exporting clearly-labeled parametric general-$k$ Theorem R1 (`WoodallThm4Prop k` explicit hypothesis) PLUS **100% UNCONDITIONAL** pure-Mathlib $k = 4, \Delta \ge 14$ (`c8free_strongClique_le_d14`) and $k = 4, \Delta \ge 15$ stability/uniqueness! |
| **R6** | **Host memory contention (`rc = 75` from `run_low_lean_candidate_v3.sh`)** | Medium (`25%`) | Low | Runner returns `rc = 75` | `lean_build.py` automatically sleeps `20 s` and retries `rc = 75` up to `30 min` with zero partial `.olean` writes. |

### 7.2 Exact Specification of the M1 Fallback Deliverable (Used ONLY If M2 Fails)

If M2 (`#1–#4 Woodall_*`) fails to close cleanly during Gate 0A, the builder pivots cleanly to the **M1 Fallback Deliverable** (`13` `KGLow` modules: `#5–#15` plus M1-scoped `Sanity_HairyK` and `StabilityUnique`, `~2,980` LOC, peak `≤ 885 MiB`), which requires **zero** Woodall code and exports:
1. **Clearly Labeled Parametric General-$k$ Headlines (`KGLow.Main_Parametric` & `KGLow.StabilityUnique`):**
   - `KGLow.c2kfree_strongClique_le_of_woodall` (`hW : WoodallThm4Prop k` explicit hypothesis, `threshR1 k ≤ Δ`),
   - `KGLow.c2kfree_strongClique_le_4k_sub_2_of_woodall` (`3 ≤ k ∧ k ≤ 9`, `4 * k - 2 ≤ Δ`, `hW : WoodallThm4Prop k`),
   - `KGLow.c2kfree_strongClique_stability_of_woodall` & `KGLow.c2kfree_strongClique_unique_of_woodall` (`threshR1 k + 1 ≤ Δ`, `hW : WoodallThm4Prop k`).
2. **100% Unconditional Pure-Mathlib $k = 4$ Headlines (`KGLow.K4_KST_N15`, `KGLow.Stability_Parametric`, `KGLow.StabilityUnique`):**
   - `KGLow.c8free_strongClique_le_d14` (`14 ≤ Δ → C.card ≤ 7 * (Δ - 3)`, ZERO Woodall!),
   - `KGLow.c8free_strongClique_stability_d15` & `KGLow.c8free_strongClique_unique_d15` (`15 ≤ Δ`, exact `≃g KGLow.hairyKDelta 4 Δ`, ZERO Woodall!),
   - Sharpness witness `boundary_k4_d14` (`77 = 77`) instantiating `c8free_strongClique_le_d14` directly.

*(Under the primary M1 + M2 path — which has a complete, constructively tested, zero-gap proof in [PROOF_R1.md](file:///workspace/research/STRC6/kglow/PROOF_R1.md) §2 — all `18` modules compile and the headline theorems in `KGLow.Main` and `KGLow.StabilityUnique` are **100% UNCONDITIONAL** for every $k \ge 3$!)*

---

## 8. Readiness Verdict

- Companion paper proof [PROOF_R1.md](file:///workspace/research/STRC6/kglow/PROOF_R1.md): **100% complete, line-by-line, zero gaps** (including self-contained Woodall 1972 Thm 4, exact zero-`nlinarith` SOS certificates for all $k \ge 3$ at `threshR1 k`, stability/uniqueness at `threshR1 k + 1`, and Zero-Woodall $k = 4, \Delta \ge 14$).
- Module DAG (`18` `KGLow` modules + `21` read-only frozen `KGen` modules): acyclic, `≤ 365` LOC/module (`≤ 395` cap), `0` `Mathlib.Tactic.*` imports, projected cold `PassMax = 230–885 MiB ≤ 1,000 MiB` on every module, Gate 0A front-loads `Woodall_*` + `KGen` closure, and all `E1–E7` errata and `V1–V6` gates specified.

Status: READY
