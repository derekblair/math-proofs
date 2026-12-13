# Independent Crossed Review — `derekblair/math-proofs` PR #220

- **Target PR:** `derekblair/math-proofs#220` (OPEN, not draft)
- **Title:** `research: C_{2k}-free strong clique ≤ (2k−1)(Δ−k+1) for all k≥3, Δ≥5k−2 (Lean, unconditional, sharp)`
- **Reviewed Commit (HEAD):** `3c746ac9fa6d8e3333ba82e6a403212740909988` (verified unchanged at start and end of review; branch `dee/strong-clique-c2k-free-general-k-linear-lean-20261130`)
- **Base Branch / Commit:** `dee/strong-clique-c6-free-delta6-k3-sat-lean-20261130` (`02d4320ace3c902a76e08867b5bbeca3aa5c463a`, PR #217)
- **Stack Constraint:** Stacked on PR #217 (which is stacked on PR #214). Even after the blocking packaging defects below are fixed and re-verified, PR #220 must not merge before PR #217 merges.
- **Reviewer Environment:** `dominic` (independent of author Derek Blair), harness `agy` (Gemini 4 Neon XHigh), scratch dir `$TMPDIR = /tmp/fh-math-neon-review-mp-pr220-20261130-phigz7d8` (`tmpfs`, 27G free at start / 17G free after Mathlib fetch; `/` untouched at 96G free; 48G available RAM).
- **Review Date (UTC):** 2026-11-30

---

## Executive Summary

**The Lean formalization itself is mathematically and formally sound and passed every first-hand technical verification:**
- All **33/33 `KGen` Lean modules** (9,458 lines) plus `lean/audit/CheckAxioms.lean` and `lean/audit/AuditTypes.lean` built cleanly from scratch under the dossier's pinned toolchain (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) across **two independent cold rebuilds**, producing **33/33 byte-identical `.olean` files**.
- `leanchecker` (`v4.33.1`) verified `KGen.Main`, `KGen.Sanity_HairyK`, and `KGen.StabilityUnique` with exit status `0`.
- All 18 declarations in `CheckAxioms.lean` and all 10 top-level declarations in our independent `reviewer_audit.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`.
- Comment/string-stripped lexical trust-escape screening returned **0 hits** across all 8 escape tokens (`sorry`, `admit`, `sorryAx`, `axiom`, `native_decide`, `ofReduceBool`, `implemented_by`, `unsafe`).
- All **6/6 first-hand tamper tests** (`5 * k - 2 → 5 * k - 3` in all 5 proof modules that use it, plus `(2 * k - 1) → (2 * k - 2)` in `Main.lean`) were rejected (`rc=1`).
- The small-matching Lean replacement modules (`SmallD_*`, `HamAvg`, `CycleInterp_*`, `Step5Bipartite`) match `README.md`'s description lemma-for-lemma and are free of vacuity defects.

**However, PR #220 at head `3c746ac9` FAILS merge readiness on dossier completeness, Checklist A (recorded-output evidence hard gate), Check 9 (errata existence), Check 7 (audit files), and Checklist E (provenance honesty):**
- **16 distinct files explicitly cited by the PR body, `README.md`, and `audit/REBUILD_SUBMITTER.md` are completely absent from commit `3c746ac9`**:
  - Recorded outputs & verification artifacts: `lean/axioms.out`, `audit/HASHES.sha256`, `audit/OLEAN_HASHES_build.sha256`, `audit/BUILD_REPORT.md`, `audit/BUILD_PROGRESS.md`, `audit/VERIFY_KG.md`, `audit/vmhwm_submitter_rebuild.tsv`, `audit/PORT_DIFF_LOG.md`, `audit/PRIOR_WORK.md`.
  - Proof & plan history artifacts: `proof/PROOF_A1.md`, `proof/PLAN_KG_ERRATA.md`, `proof/CRITIQUE_KG.md`, `proof/PLAN_KG.md`, `proof/KGEN.md`.
  - Tooling: `tools/` (`tools/check_port_diff.py`).
- Every preceding dossier in this series (`#188`, `#204`, `#208`, `#210`, `#214`, `#217`) commits its `lean/axioms.out`, `audit/VERIFY_*.md`, `audit/BUILD_REPORT.md`, `audit/HASHES.sha256`, `audit/OLEAN_HASHES_build.sha256`, `audit/PRIOR_WORK*.md`, and `proof/` files. Commit `3c746ac9` ships only the Lean sources, `CheckAxioms.lean`/`AuditTypes.lean` (commands without recorded output), `gen_setup.py`/`replay_kg.py`, `README.md`, and `audit/REBUILD_SUBMITTER.md` (prose pointing to 16 missing files).
- Under Checklist A (*"A PR whose verification evidence is commands-without-output does not merge"*), Check 9 (*"Confirm the errata file exists and the fixes it names are present in the Lean code"*), and Checklist E (provenance honesty — citing an independent verify PASS and critique/errata without attaching those reports or naming sessions), commit `3c746ac9` cannot merge until the missing dossier files are committed (or reconciled cleanly) and re-checked.

---

## 0. Preflight: Disk, RAM, Diff Scope, and Head Stability

- **Disk / RAM preflight:**
  - `/tmp` (`$TMPDIR`): `31G` total, `27G` available before build (`17G` available after fetching Mathlib `0df444a3` and completing both rebuilds).
  - `/`: `225G` total, `120G` used, `96G` available before and after review (untouched; zero writes to `/`).
  - RAM: `61G` total, `48G` available.
- **Git diff scope (`02d4320ace3c902a76e08867b5bbeca3aa5c463a..3c746ac9fa6d8e3333ba82e6a403212740909988`):**
  - `41 files changed, 10048 insertions(+)` — all files added (`A`), **0 files touched outside** `research/dossiers/strong-clique-c2k-free-general-k-lean/`.
  - Breakdown: 33 Lean modules under `lean/KGen/` totaling **9,458 lines** (exact match to PR body and `README.md:6`), 2 Lean audit scripts (`lean/audit/AuditTypes.lean`, `lean/audit/CheckAxioms.lean`), 2 Python scripts (`lean/gen_setup.py`, `lean/replay_kg.py`), `lean/lean-toolchain`, `lean/MATHLIB-REVISION.txt`, `README.md` (156 lines), and `audit/REBUILD_SUBMITTER.md` (15 lines).
- **CI checks on `3c746ac9`:** 2/2 `Lean Action CI / build` `SUCCESS` (covers repo `lean/` only, not this standalone dossier).
- **Toolchain pin verified in dossier:**
  - `lean/lean-toolchain`: `leanprover/lean4:v4.33.1`
  - `lean/MATHLIB-REVISION.txt`: `mathlib4 0df444a360eaa60ab8c11dca51a86af692955474 (as pinned by google-deepmind/formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53)`
- **Head stability:** Confirmed `headRefOid = 3c746ac9fa6d8e3333ba82e6a403212740909988` unchanged at start and end of review.

---

## 1. Per-Check Verification Results (Checks 1–9)

### Check 1 — Headline Theorem (`KGen.c2kfree_strongClique_le`) — **MATCH**
- **Location:** `lean/KGen/Main.lean:24-34` (plus corollaries `c2kfree_strongClique_le_maxDegree` at lines 48–58 and `c2kfree_strongClique_le_fin` at lines 61–72).
- **Observed statement (elaborated via `#check @KGen.c2kfree_strongClique_le`):**
  ```lean
  theorem c2kfree_strongClique_le
      {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
      (hmax : G.maxDegree ≤ Δ)
      (hC2k : ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k)
      (C : Finset (Sym2 V))
      (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet)
      (hC_dist : ∀ e₁ ∈ C, ∀ e₂ ∈ C,
        ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
        G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) :
      C.card ≤ (2 * k - 1) * (Δ - k + 1)
  ```
- **Verification:**
  - Quantifiers: universal over arbitrary universe-polymorphic finite type `{V : Type u_1} [Fintype V]`, `G : SimpleGraph V`, `[DecidableRel G.Adj]`, `{k Δ : ℕ}` with `3 ≤ k` and `5 * k - 2 ≤ Δ` (so `Δ > k`, making `ℕ` subtraction `Δ - k` exact).
  - Degree condition: `G.maxDegree ≤ Δ`.
  - Cycle condition: `¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k` — forbids cycles of length **exactly** `2 * k` (not at most `2 * k`, not merely induced `C_{2k}`).
  - Strong clique condition: `C : Finset (Sym2 V)`, `∀ e ∈ C, e ∈ G.edgeSet`, pairwise `G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2` (pure Mathlib; no custom predicate in the public signature, no `open Classical` in the signature).
  - Bound: `C.card ≤ (2 * k - 1) * (Δ - k + 1)` — exact match.
  - Confirmed via `lean/audit/AuditTypes.lean` (`rc=0`, no `open Classical`) and our independent `reviewer_audit.lean` (`rc=0`).

### Check 2 — Sharpness, Stability, and Uniqueness — **MATCH**
- **Sharpness (`KGen.hairyKDelta_sharp`, `lean/KGen/Sanity_HairyK.lean:183-191`):**
  - Range: `∀ (k Δ : ℕ), 3 ≤ k → 2 * k - 1 ≤ Δ → ...` — exact match to PR body & README.
  - Construction (`hairyKDelta k Δ`, lines 22–53): `K_{2k - 1}` core on vertices `< 2 * k - 1` inside `Fin ((2 * k - 1) * (Δ + 3 - 2 * k))`, with each vertex `v ≥ 2 * k - 1` a leaf attached to `v % (2 * k - 1)` (giving `Δ + 2 - 2k` pendant leaves per core vertex). Computable `DecidableRel` instance.
  - Proves unconditionally: `(hairyKDelta k Δ).maxDegree = Δ`, no cycle of length `2 * k`, every edge is in `edgeSet`, `edgeFinset` is a strong clique (`lineGraph.edist ≤ 2`), and `(hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1)`.
  - Anti-vacuity attainment (`hairyKDelta_attains_theoremA1`, lines 296–303): instantiates `c2kfree_strongClique_le_maxDegree` on `hairyKDelta k Δ` for all `3 ≤ k`, `5 * k - 2 ≤ Δ`.
  - Concrete boundary & empty checks: `boundary_k3_d13` (`55` edges, `Δ = 13`, lines 306–316), `boundary_k4_d18` (`105` edges, `Δ = 18`, lines 319–329), `empty_graph_nonvacuity` (`Fin 0`, lines 332–342).
- **Stability (`KGen.c2kfree_strongClique_stability`, `lean/KGen/Stability.lean:165-180`):**
  - Range: `3 ≤ k`, `5 * k - 1 ≤ Δ` (with `[DecidableEq V]`), and `(2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (5 * k - 1) ≤ C.card`.
  - Proves existence of `U : Finset V` with `U.card = 2 * k - 1`, `G[U]` a clique, every `e ∈ C` meets `U`, every `w ∉ U` has `≤ 1` `G`-neighbor in `U`, and every `u ∈ U` has `≤ Δ - (2 * k - 2)` edges of `C` leaving `U`. Exact match to `README.md:35-39`.
- **Uniqueness (`KGen.c2kfree_strongClique_unique_extremal`, `lean/KGen/StabilityUnique.lean:349-365`):**
  - Range: `3 ≤ k`, `5 * k - 1 ≤ Δ`, `C.card = (2 * k - 1) * (Δ - k + 1)`.
  - Conclusion: `Nonempty (((SimpleGraph.fromEdgeSet (C : Set (Sym2 V))).induce {v : V | ∃ w, s(v, w) ∈ C}) ≃g hairyKDelta k Δ)`. Exact match to PR body and `README.md:40-42`.

### Check 3 — Scope Honesty ("Not covered") — **MATCH**
- Checked PR body and `README.md:49-60`. Neither claims any excluded range:
  - `k ≥ 4` with `2k - 1 ≤ Δ ≤ 5k - 3`: explicitly stated open (`README.md:51-53`).
  - `Δ ≤ 2k - 2`: explicitly excluded, citing `#185` (`F_k` family at `Δ = 2k - 2`) and `K_4` at `k = 3, Δ = 3` (`README.md:54`).
  - `k = 2`: explicitly not treated (`README.md:55`).
  - `k = 3` overlap: explicitly notes this gives only `Δ ≥ 13`, weaker than `#214` (`Δ ≥ 7`), `#152`/`#217` (`Δ = 5, 6`), and `#185` (false at `Δ = 4`) (`README.md:56-59`).
  - Stability & uniqueness: explicitly noted as `Δ ≥ 5k - 1` only, not `Δ = 5k - 2` (`README.md:60`).

### Check 4 — Small-Matching Divergence (README vs Lean Code vs Missing Paper Proof) — **PARTIAL / LEAN MATCHES README, `proof/PROOF_A1.md` MISSING**
- **Lean code vs `README.md:71-78` — EXACT MATCH:**
  1. **Filter `U'`** (`SmallD_Refute.lean:59,158`, `UnifiedAccounting.lean:24-26`): defines `extNbrs C U x := Finset.univ.filter (fun w => w ∉ U ∧ s(x, w) ∈ C)` and `U' := U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)`. `smallD_U'_ge_k_succ_one` (`SmallD_Bounds.lean:174-198`) eliminates `U'.card ≤ k` via `card_edgeFinset_le_of_filter_decomp` and scalar arithmetic.
  2. **Sparse `G[U']` branch** (`SmallD_Refute.lean:167-169`, `SmallD_Closure.lean:108-168`, `HamAvg.lean`, `CycleInterp_Perm.lean`, `CycleInterp_Main.lean`, `SmallD_Realize.lean`): when `(inducedEdges G U').card ≤ (U'.card - k) * (U'.card - 1)`, defines `edgeWeight G f a b := if G.Adj (f a) (f b) then 1 else 2`, establishes `(U'.card - 1) * (2 * k) ≤ ∑_{a ≠ b} edgeWeight G f a b`, applies `exists_hamWt_ge_of_sum_ge` (`HamAvg.lean:174`, from exact averaging identity `weighted_cycle_ham_avg` at `HamAvg.lean:143`) to obtain a Hamilton permutation `π₀` of weight `≥ 2 * k`, applies `even_weight_cycle_interpolation` (`CycleInterp_Main.lean:337-392`) to obtain a simple cycle `c` of exact weight `2 * k`, and calls `c2k_of_simpleCycle_2k` (`SmallD_Realize.lean:167-332`) to replace each non-edge (at most `k` of them) by a distinct common `G`-neighbor in `V \ U` (guaranteed `≥ k` per non-edge by `common_neighbors_ge_of_nonadj` in `Step5Bipartite.lean:269-282`), producing a `2k`-cycle via `CCKP43M.list_to_isCycle`.
  3. **Dense `G[U']` branch (`k + 1 ≤ |U'| ≤ 2k - 2`)**:
     - If `1 ≤ T ∨ U.card < 2 * k - 1`, `smallD_dense_T_pos_or_short_U` (`SmallD_Bounds.lean:312-342`) refutes it purely arithmetically.
     - Remaining case `T = 0 ∧ U.card = 2 * k - 1`: `smallD_dense_T0_refute` (`SmallD_Refute.lean:43-137`) forms complement graph `F := Hᶜ` on `Fin U'.card`, uses `nat_T0_bounds` (`SmallD_T0Bounds.lean:132-202`) to deduce `4 * r ≤ k + 3` and `r * (k + 2) ≤ F.edgeFinset.card` (where `r = |U \ U'|`), applies `exists_pathList_of_edgeCard` (`SmallD_Forest.lean:192-379`, strong induction on `t` peeling degree-`≥ 2t` cherries or extracting a `(t+1)`-matching) to obtain vertex-disjoint `F`-paths with `≥ r + 1` edges, lifts them to a Hamilton permutation `π₀` traversing `≥ r + 1` edges of `F` via `perm_of_pathList` (`SmallD_PermLift.lean:87-151`), giving `hamWt ≥ |U'| + r + 1 = 2 * k`, and closes via `absurd_of_hamWt_ge`.
  4. **Extremal `|U'| = 2k - 1` branch** (`SmallD_Refute.lean:177-222`): forces `T = 0`, `U' = U`, and `G[U]` complete via `absurd_of_U'_eq_two_k_sub_one` (`SmallD_Closure.lean:47-104`, building a Hamilton permutation starting with any non-edge, of weight `≥ 2 + (2k - 2) = 2k`).
  5. **`Step5Bipartite.lean`** (lines 109–222): directly constructs a `2k`-cycle from `K_{k,k}` via `altZip` + `list_to_isCycle` (`complete_bipartite_isCycle_two_mul`) and proves `strongClique_bipartite_cut_le` and `common_neighbors_ge_of_nonadj`.
- **Gap / Defect:** `proof/PROOF_A1.md` (cited in both the PR body and `README.md:64,80,87`) and `audit/VERIFY_KG.md` (cited in `README.md:79` for the verifier's lemma-by-lemma check) **do not exist in commit `3c746ac9`**. Thus the Lean replacement code was verified directly against `README.md` (and independently checked for soundness), not against `proof/PROOF_A1.md`.

### Check 5 — Axioms (Re-derived First-Hand) — **PASS (ON CODE); `lean/axioms.out` MISSING FROM PR**
- Rebuilt all 33 modules from scratch on `dominic` under `leanprover/lean4:v4.33.1` + Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and ran BOTH `lean/audit/CheckAxioms.lean` (via `replay_kg.py`) and our independent `$TMPDIR/reviewer_audit.lean`.
- **Verbatim `#print axioms` output from `replay-run1/CheckAxioms.out` (all 18 declarations):**
  ```
  'KGen.CCKP43M.cckp_lemma43_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.CCKP43M.cckp_lemma43_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.matchingNumber_le_two_k_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.tutte_berge_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.even_weight_cycle_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.weighted_cycle_ham_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.complete_bipartite_isCycle_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.common_neighbors_ge_of_nonadj' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.c2kfree_strongClique_le' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.c2kfree_strongClique_le_maxDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.c2kfree_strongClique_le_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.hairyKDelta_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.hairyKDelta_attains_theoremA1' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.boundary_k3_d13' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.boundary_k4_d18' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.empty_graph_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.c2kfree_strongClique_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
  'KGen.c2kfree_strongClique_unique_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Independent `$TMPDIR/reviewer_audit.lean` (`rc=0`)** confirmed the identical `[propext, Classical.choice, Quot.sound]` triple for all 10 top-level theorems (`c2kfree_strongClique_le`, `_maxDegree`, `_fin`, `hairyKDelta_sharp`, `hairyKDelta_attains_theoremA1`, `c2kfree_strongClique_stability`, `c2kfree_strongClique_unique_extremal`, `boundary_k3_d13`, `boundary_k4_d18`, `empty_graph_nonvacuity`).
- **Missing PR artifact:** `lean/axioms.out` (cited by `README.md:111` and `audit/REBUILD_SUBMITTER.md:11`) is **not committed** in `3c746ac9` (see Blocking Finding B1).

### Check 6 — Lexical Trust-Escape Screen (Checklist C) — **PASS**
- Stripped nested `/- ... -/` block comments, `-- ...` line comments, and `"..."` string literals (preserving line numbers) across all **33 `KGen` modules** and **2 audit files** (`AuditTypes.lean`, `CheckAxioms.lean`), then scanned whole-word for all 8 required tokens:
  | Token | `KGen/**/*.lean` (33 files) | `audit/*.lean` (2 files) |
  |---|---:|---:|
  | `sorry` | 0 | 0 |
  | `admit` | 0 | 0 |
  | `sorryAx` | 0 | 0 |
  | `axiom` | 0 | 0 |
  | `native_decide` | 0 | 0 |
  | `ofReduceBool` | 0 | 0 |
  | `implemented_by` | 0 | 0 |
  | `unsafe` | 0 | 0 |
- Additional hygiene scan across the 33 `KGen` modules found **0** occurrences of `set_option`, `extern`, `partial`, `opaque`, `macro`, `elab`, `syntax`, `attribute`. `open scoped Classical` is absent from `Main.lean`, `Sanity_HairyK.lean`, `Stability.lean`, `StabilityUnique.lean`, `LargeD_Step3.lean`, `SmallD_*.lean`, `HamAvg.lean`, `CycleInterp_*.lean`, and `Step5Bipartite.lean` (confined to ported `CCKP43M/*`, `Defs.lean`, `TutteBerge*.lean`, and a private `ClassicalBridge` section in `UnifiedAccounting.lean:215-262`).

### Check 7 — Dossier's Own Verification Records & First-Hand Tamper Tests — **FAIL ON MISSING AUDIT FILES; PASS ON FIRST-HAND REBUILD & TAMPER TESTS**
- **Missing dossier audit files (Blocking):** Only `audit/REBUILD_SUBMITTER.md` (15 lines) exists in `audit/`. Every other verification record referenced by the PR body, `README.md`, and `audit/REBUILD_SUBMITTER.md` is **absent from commit `3c746ac9`**:
  - `audit/VERIFY_KG.md` (claimed independent verifier PASS report) — **MISSING**
  - `audit/BUILD_REPORT.md` and `audit/BUILD_PROGRESS.md` — **MISSING**
  - `audit/HASHES.sha256` (source hashes claimed matched by `REBUILD_SUBMITTER.md:3`) — **MISSING**
  - `audit/OLEAN_HASHES_build.sha256` (33 `.olean` hashes claimed matched by `REBUILD_SUBMITTER.md:10`) — **MISSING**
  - `audit/vmhwm_submitter_rebuild.tsv` (memory table cited by `REBUILD_SUBMITTER.md:15`) — **MISSING**
  - `audit/PORT_DIFF_LOG.md` and `tools/check_port_diff.py` — **MISSING**
  - `lean/axioms.out` — **MISSING**
- **First-hand deterministic rebuild (reviewer-verified):**
  - Ran `lean/replay_kg.py` verbatim twice from scratch into empty directories (`replay-run1`, `replay-run2`):
    - Run 1: 33/33 modules `rc=0`, `CheckAxioms` `rc=0`, `AuditTypes` `rc=0` (0 bytes output), `REPLAY OK`. Peak VmHWM: `1022.5 MiB` (`KGen.SmallD_Bounds`), `1022.3 MiB` (`KGen.SmallD_T0Bounds`).
    - Run 2: 33/33 modules `rc=0`, `CheckAxioms` `rc=0`, `AuditTypes` `rc=0`, `REPLAY OK`. Peak VmHWM: `1041.6 MiB` (`KGen.SmallD_T0Bounds`), `1031.6 MiB` (`KGen.SmallD_Bounds`).
    - `diff -u olean_hashes_run1.sha256 olean_hashes_run2.sha256`: **0 diffs — 33/33 byte-identical `.olean` files** (manifest sha256 `7301542534135dc15b58cafddd6f542653ed0a972c2bad5c7723bd85d9ae690d`).
    - Note: Because `audit/OLEAN_HASHES_build.sha256` is missing from the PR, we could verify self-determinism on `dominic` but could **not** cross-check our `.olean` hashes against the submitter's recorded hashes.
- **First-hand tamper tests (6/6 rejected, `rc=1`):**
  1. `KGen/LargeD_Step3.lean` (`5 * k - 2` → `5 * k - 3`, 8 replacements): **FAILED `rc=1`** (`omega` counterexample at lines 35, 71; type mismatch at line 80).
  2. `KGen/SmallD_Bounds.lean` (`5 * k - 2` → `5 * k - 3`, 16 replacements): **FAILED `rc=1`** (`omega` counterexample at line 67 and line 304).
  3. `KGen/SmallD_T0Bounds.lean` (`5 * k - 2` → `5 * k - 3`, 24 replacements): **FAILED `rc=1`** (`omega` counterexample at line 174).
  4. `KGen/SmallD_Refute.lean` (`5 * k - 2` → `5 * k - 3`, 7 replacements): **FAILED `rc=1`** (application type mismatch on `hΔ` at lines 111, 162).
  5. `KGen/Main.lean` (`5 * k - 2` → `5 * k - 3`, 5 replacements): **FAILED `rc=1`** (application type mismatch on `hΔ` at lines 44, 45).
  6. `KGen/Main.lean` (`(2 * k - 1) * (Δ - k + 1)` → `(2 * k - 2) * (Δ - k + 1)`, 3 replacements): **FAILED `rc=1`** (type mismatch at lines 44, 45).

### Check 8 — Prior Work — **INTERNAL SUMMARY CONSISTENT, BUT `audit/PRIOR_WORK.md` MISSING**
- `README.md:133-156` is internally consistent and candid:
  - States search date/times (2026-11-30, 04:46–04:52 PST; re-checked ~08:20 PST) and sources (web search, arXiv API newest-first, OpenAlex forward citations of CvBKP 2020 and CCKP 2021).
  - Lists best published bounds found (`10k²(Δ − 1)` CvBKP Thm 8(ii); `(2k − 1)Δ + (2k − 1)²` CCKP Thm 1.5; `(2k − 1)(Δ − 1) + 2` for `{C_{2k}, C_{2k+1}, C_{2k+2}}`-free CvBKP Thm 8(iii); Kumar–Mohar–Pragada arXiv:2607.02698 general `Δ²` bound).
  - Explicitly caveats that Google Scholar, MathSciNet, and zbMATH were not used, paywalled journal versions were not read, OpenAlex coverage is incomplete, and unindexed/recent manuscripts cannot be excluded, concluding `"new" here means "not found by these searches"`.
- **Gap:** The cited log `audit/PRIOR_WORK.md` (`README.md:135`) **does not exist in commit `3c746ac9`** (unlike PR #217, which committed `audit/PRIOR_WORK.md`).

### Check 9 — Plan History & Errata — **FAIL (ERRATA FILE MISSING)**
- The PR body and `README.md:85-90` assert:
  - `proof/KGEN.md`, `proof/PROOF_A1.md`, `proof/PLAN_KG.md`, `proof/CRITIQUE_KG.md`, and `proof/PLAN_KG_ERRATA.md` ("4 major fixes. These were applied as binding errata").
- **Observed:** The entire `proof/` directory is **absent from commit `3c746ac9`**. `proof/PLAN_KG_ERRATA.md` does not exist anywhere in the repo at `3c746ac9`. Consequently, the brief's explicit requirement (*"Confirm the errata file exists and the fixes it names are present in the Lean code (spot-check at least one)"*) **fails**.

---

## 2. Comparator Attempt & Buzzard's Q1–Q4 Status

### Comparator / Export Attempt (First-Hand)
Because this dossier pins Lean `v4.33.1`, we tested `v4.36.0` export tooling (and `v4.34.1` `lean4export`) directly on our freshly built `v4.33.1` `KGen/Main.olean` (no `--inadvisably-no-sandbox` used):
1. **`bakkie` Lean `v4.36.0` `leanexport`** (`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`):
   - Command: `LEAN_PATH=/home/derekblair/.cache/kgen-export-test-F4szSN leanexport KGen.Main -- KGen.c2kfree_strongClique_le` (temp dir removed after test)
   - Exit code: `1`
   - Exact error: `uncaught exception: failed to read file '/home/derekblair/.cache/kgen-export-test-F4szSN/KGen/Main.olean', incompatible header`
2. **`dominic` Lean `v4.36.0-rc2` `leanexport`:**
   - Exit code: `1`
   - Exact error: `uncaught exception: failed to read file '/tmp/fh-math-neon-review-mp-pr220-20261130-phigz7d8/replay-run1/olean/KGen/Main.olean', incompatible header`
3. **`dominic` `lean4export` (`v4.34.1`):**
   - Exit code: `1`
   - Exact error: `uncaught exception: failed to read file '/tmp/fh-math-neon-review-mp-pr220-20261130-phigz7d8/replay-run1/olean/KGen/Main.olean', incompatible header`

### Q1–Q4 Summary
- **Q1 (Statement matches informal statement):** **PASS.** `KGen.c2kfree_strongClique_le`, `hairyKDelta_sharp`, `c2kfree_strongClique_stability`, and `c2kfree_strongClique_unique_extremal` match CvBKP Conjecture 7 for `Δ ≥ 5k − 2`, all `k ≥ 3`, sharp for `Δ ≥ 2k − 1`, stability/uniqueness for `Δ ≥ 5k − 1`, with pure Mathlib signatures and no `open Classical` leakage.
- **Q2 (Code compiles):** **PASS.** Built all 33/33 `KGen` modules + `CheckAxioms.lean` + `AuditTypes.lean` cleanly from scratch twice under pinned `v4.33.1` + Mathlib `0df444a3` (`REPLAY OK`, `rc=0`, 33/33 byte-identical `.olean` files).
- **Q3 (Code proves the theorem as stated):** **PASS BY FALLBACK EVIDENCE ONLY.**
  - **Gap stated explicitly:** Full comparator/export compliance could not run because `v4.36.0` `leanexport` rejects `v4.33.1`-built `.olean` headers (`incompatible header`, `rc=1`, confirmed first-hand on `bakkie` `v4.36.0` and `dominic` `v4.36.0-rc2`). Additionally, the dossier's own recorded independent verification (`audit/VERIFY_KG.md`) is missing from commit `3c746ac9`.
  - **Fallback evidence established first-hand by this reviewer:** (i) exact elaborated statement-identity verification (`#check @...` in `reviewer_audit.lean` + `AuditTypes.lean`, `rc=0`); (ii) first-hand `#print axioms` audit (strictly `[propext, Classical.choice, Quot.sound]`); (iii) independent Lean 4 kernel replay via `v4.33.1` `leanchecker KGen.Main KGen.Sanity_HairyK KGen.StabilityUnique` (`rc=0`); (iv) 6/6 first-hand tamper tests rejected (`rc=1`); (v) full source inspection of headline, sharpness, stability, uniqueness, and small-matching replacement modules.
- **Q4 (No kernel exploit):** **PASS.** 0 hits on comment/string-stripped lexical screen across all 8 trust-escape tokens and 0 custom axioms (`[propext, Classical.choice, Quot.sound]` only).

---

## 3. Review Checklist Annex (A–E)

### A. Recorded-Output Evidence (Hard Gate) — **FAIL ON PR ARTIFACT** (Reviewer Outputs Attached Below)
- **PR #220 commit `3c746ac9` status:** **FAILS HARD GATE.** The PR commits `lean/audit/CheckAxioms.lean`, `lean/audit/AuditTypes.lean`, and `lean/replay_kg.py` (commands/scripts) plus prose in `audit/REBUILD_SUBMITTER.md` and `README.md`, **without** committing `lean/axioms.out`, `audit/HASHES.sha256`, `audit/OLEAN_HASHES_build.sha256`, `audit/BUILD_REPORT.md`, `audit/VERIFY_KG.md`, or `audit/vmhwm_submitter_rebuild.tsv`. Per Checklist A: *"A PR whose verification evidence is commands-without-output does not merge."*
- **Reviewer's own recorded verification evidence (bound to `3c746ac9` and toolchain pin):**
  - **Toolchain pin:** `leanprover/lean4:v4.33.1` (`Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`), Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
  - **Exact build command (run 1 & run 2):**
    ```bash
    python3 "$DOSSIER/lean/replay_kg.py" \
      --lean "$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean" \
      --mathlib-path "$MLP" \
      --src "$DOSSIER/lean" \
      --out "$TMPDIR/replay-run1" \
      --audit "$DOSSIER/lean/audit/CheckAxioms.lean" "$DOSSIER/lean/audit/AuditTypes.lean"
    ```
  - **Exit status & log hashes:**
    - Run 1: exit `0` (`REPLAY OK`); log `$TMPDIR/replay-run1/replay.log` (135 lines), sha256 `d1afc38769a960243afd6b8f1a8a1b620d4fdbd7a8681012c772ca270818d472`.
    - Run 2: exit `0` (`REPLAY OK`); log `$TMPDIR/replay-run2/replay.log`, sha256 `b8cbf7b8a962b708407f47577dc092862b3046ac5982e34c1ac36d8e2a5a8aec`.
    - Determinism: `$TMPDIR/olean_hashes_run1.sha256` and `$TMPDIR/olean_hashes_run2.sha256` both have sha256 `7301542534135dc15b58cafddd6f542653ed0a972c2bad5c7723bd85d9ae690d` (33/33 identical `.olean` files).
    - `leanchecker` (`v4.33.1`): `LEAN_PATH="$TMPDIR/replay-run1/olean:$MLP" ~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/leanchecker KGen.Main KGen.Sanity_HairyK KGen.StabilityUnique` → exit `0`.
  - **Verbatim `#print axioms` output:** attached in Check 5 above (18/18 declarations strictly `[propext, Classical.choice, Quot.sound]`).
  - **Source file SHA-256 hashes at commit `3c746ac9` (all 41 files in dossier):**
    ```
    1a7f2eff3cc11bdf505d8e4b1f500afc8b14d802498f17beecafcb374bda074c  ./audit/REBUILD_SUBMITTER.md
    efc384af358b496cccfbb2eb4b8b8e011baace45b8f9531ab25474aa66a47bc7  ./lean/audit/AuditTypes.lean
    c07745c770571ef822f9da264e5094610676239261df6976f7552112ec711110  ./lean/audit/CheckAxioms.lean
    24af6a3f448bdd1997a5302b743f4b6f563b0b33abbf5ade627c0c3e7971b11e  ./lean/gen_setup.py
    c0a4c005d101e8560bb5cb29f122f3c9fdaf1e60e27087b1fbcf2e05a541720f  ./lean/KGen/CCKP43M/BipartitePath.lean
    c2a5629c5fe9969ff34884953a5c3900d250eca829d9e0fc608cc2da5d29554e  ./lean/KGen/CCKP43M/Claim44.lean
    cac206f1b36ccafa1a172dbcc75970bafb9fe6a830c3a14f5de4af516246c102  ./lean/KGen/CCKP43M/Claim45.lean
    e850eaceb9f057f044b473c6d02bc3b34fa0e7c192cee7dc64a45d2626a2b546  ./lean/KGen/CCKP43M/Claim46_Sub1.lean
    1b05634949a2851dfe39a07118e53b21cf78257bb26d11e604ea048052033861  ./lean/KGen/CCKP43M/Claim46_Sub2.lean
    0009a6ab720a3d6b8c24270b91f54b18da9a6113041107e362118ccae0f9634c  ./lean/KGen/CCKP43M/Claims44_Helpers.lean
    0bd64cc833f38f3b95b6137d59963f373b9d2e4fb1f03f9722a82c8416c0ff16  ./lean/KGen/CCKP43M/Defs_A.lean
    80ef1cc34858b5057b330c7d47c4596d1e6bc83554332c5b561291152bb9a912  ./lean/KGen/CCKP43M/Defs_B.lean
    33a2a04334ce78be1187ee0aa6aa38ad9b46abe5ee0ea662e08d53df694c2d34  ./lean/KGen/CCKP43M/Main.lean
    10b7ef96911c4d63a5ed14a7fa94bd97cba896edc5e115594c0b5250fd645602  ./lean/KGen/CCKP43M/PathLemma_A.lean
    0ddd941c76a665675fdd17ad7f167d5da10205758af7be0b574b4a1744558949  ./lean/KGen/CCKP43M/PathLemma_B.lean
    d7d33e353d171fbaa23e5354137796afd35cb07140fff2aae976bec5be631559  ./lean/KGen/CCKP43M/Special_A.lean
    093412c9af741178ac75d5164f2682428a073c1538006f1baa5c28a15cc88493  ./lean/KGen/CCKP43M/Special_B.lean
    d9dc873773cb4f9fbe2a4751e5fa84089f9ab54cb8521eab5bf67ba91659fcec  ./lean/KGen/CycleInterp_Main.lean
    6003bfca38633f110f8a597324a6c3572369903b727165036aec846f01327c64  ./lean/KGen/CycleInterp_Perm.lean
    a3aec9bba4a39de852990da1be495556c02f8000b39e169e6ada552346c98435  ./lean/KGen/Defs.lean
    1bda53c81fcc58ee22d2dc738339b5c8bff56883b90f2fda1fb50cb7ac2b6a07  ./lean/KGen/HamAvg.lean
    ff2d06a82e44bdbd5545061ba3b6a4c023dde21bdd5ecacc34e58c9d7a89c39e  ./lean/KGen/LargeD_Step3.lean
    b46e8cae6bf5b76a9f4a92a6e60278047ab2640ea4b85f065143f162f8713982  ./lean/KGen/Main.lean
    273b9713cc3a1062766044b773891d9fe8bc81a73fcd4f43b822353488fbc87d  ./lean/KGen/Sanity_HairyK.lean
    fbf661fe196085a3308a97be6484e114d0020fc82a1015bdbf0347f0d741dbc8  ./lean/KGen/SmallD_Bounds.lean
    e17c27874f6ed0c287e4c0eb4a8f39f7530a36a95631598917196108c7757e22  ./lean/KGen/SmallD_Closure.lean
    976921509fca27483c9dbb288540ced1168ae489e052f0b2c8b5c20a5d2fca9c  ./lean/KGen/SmallD_Forest.lean
    cd23cc68f17191ed3b98d3a519e9d1c2f16d9854ccc566049e1103de295c4115  ./lean/KGen/SmallD_PermLift.lean
    9fd358675aeb5f0e7d3c9da396b97965a2b22627ed05470b98009f6b329a6c5a  ./lean/KGen/SmallD_Realize.lean
    ea319f6f185444eebe396d7c3d98fa15017bd30217a912877b07efdc7a9673bf  ./lean/KGen/SmallD_Refute.lean
    e910af493e78a24231add2d82d141877c08eeebc9a478809c01021e70499e92e  ./lean/KGen/SmallD_T0Bounds.lean
    751f83b4c89306c738fea146f58c931bdf737fe226422e5ab48e1bc163ac47c0  ./lean/KGen/Stability.lean
    f543172454ccb6f0388987b598962552c5f1bbff05d7ea7c668f5e9ce7b8c400  ./lean/KGen/StabilityUnique.lean
    f5008a227ce48bf6f1797ca12d82d3757646fd9799c2be74c980840fdb271757  ./lean/KGen/Step5Bipartite.lean
    27b20f898c29263665b31ce77e49183b154bd7aeeab757fbd1264a6ea44dfc2d  ./lean/KGen/TutteBergeEasy.lean
    c535ff04ebcad3b165c20c0ddd88bd43cf03eb2ac4f10b3537079ecafc9ed136  ./lean/KGen/TutteBerge.lean
    c24c3e14de4baab8ac856314a63ce78aa258b139bf6fedcddfb6ef203ca83add  ./lean/KGen/UnifiedAccounting.lean
    3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  ./lean/lean-toolchain
    f393af77831951ca861686073372c0720541d06db7d1fac111d9b525d55039c7  ./lean/MATHLIB-REVISION.txt
    80e45ef063aff03b10813bb49327735561a91d47df18665bb74a0c5437630218  ./lean/replay_kg.py
    325e51fc9b2e5eed491d002eb365a59105a615134a660070a9ca8e7b0fb9744b  ./README.md
    ```

### B. Vacuity Checklist — **ALL CLEAR**
1. **Hidden hypotheses in data types:** **CLEAR.** Headline theorems (`Main.lean:24-72`, `Stability.lean:165-180`, `StabilityUnique.lean:349-365`) use exclusively Mathlib types (`SimpleGraph V`, `Fintype V`, `DecidableRel G.Adj`, `Finset (Sym2 V)`, `G.Walk`, `Walk.IsCycle`, `G.lineGraph.edist`, `G.maxDegree`, `SimpleGraph.Iso`, `SimpleGraph.fromEdgeSet`, `SimpleGraph.induce`). The only custom object appearing in a public statement is `KGen.hairyKDelta` (`Sanity_HairyK.lean:46-50`), an explicit computable graph on `Fin ((2 * k - 1) * (Δ + 3 - 2 * k))`. Internal structures (`SimpleCycle` in `CycleInterp_Perm.lean:42-45`, `IsXMPath`/`IsXSpecial` in `CCKP43M/Special_A.lean:22,95`) do not leak into headline statements.
2. **Vacuous branches doing the real work:** **CLEAR.** Non-vacuity is explicitly witnessed for all `k ≥ 3, Δ ≥ 5k − 2` by `hairyKDelta_attains_theoremA1` (`Sanity_HairyK.lean:296-303`), concrete witnesses `boundary_k3_d13` (`55` edges) and `boundary_k4_d18` (`105` edges), and `empty_graph_nonvacuity` (`Fin 0`). Furthermore, `c2kfree_strongClique_unique_extremal` constructs an explicit bijection `Equiv.ofBijective` and graph isomorphism `≃g` (`StabilityUnique.lean:166-343`), and `hairyKDelta_sharp` explicitly constructs the extremal family and proves all 5 properties unconditionally (`Sanity_HairyK.lean:183-292`).
3. **Regularity/positivity asserted instead of constructed:** **CLEAR.** Natural-number subtraction `Δ - k + 1` and `Δ + 3 - 2 * k` are non-truncating under `3 ≤ k` and `5 * k - 2 ≤ Δ` (or `2 * k - 1 ≤ Δ` in sharpness). All arithmetic identities cast explicitly to `ℤ` with positivity/inequality proofs verified by Lean.
4. **Standing checks (quantifier order, constants before data, no input-dependent oracle in definitions):** **CLEAR.** Quantifiers `{V} [Fintype V] G {k Δ}` with `3 ≤ k`, `5 * k - 2 ≤ Δ`, `G.maxDegree ≤ Δ` match the informal theorem; no oracle or hidden parameter exists in any statement definition.

### C. Lexical Trust-Escape Screen — **CLEAR**
- Executed comment/string-stripped whole-word scan across all 33 `KGen` modules and 2 audit files: **0 active hits** for `sorry`, `admit`, `sorryAx`, `axiom`, `native_decide`, `ofReduceBool`, `implemented_by`, `unsafe` (see Check 6 table).

### D. Strength Delta — **HONESTLY STATED (PARTIAL PROGRESS NAMED)**
- **Strongest published conjecture (CvBKP Conjecture 7 / CCKP equivalent form):** For all `k ≥ 2` and all `Δ ≥ 2k − 1`, every `C_{2k}`-free graph of maximum degree `Δ` has strong clique number at most `(2k − 1)(Δ − k + 1)`.
- **Proved statement vs conjecture:** **Weaker in parameter range (partial progress), equal in bound and sharpness within the proved range.**
  - **Exact delta:**
    1. Proves `k ≥ 3` and `Δ ≥ 5k − 2` only — leaves open `2k − 1 ≤ Δ ≤ 5k − 3` for all `k ≥ 4`, and `k = 2` (`C_4`-free).
    2. For `k = 3`, yields only `Δ ≥ 13` (strictly weaker than the series' dedicated `k = 3` results: `#214` at `Δ ≥ 7`, `#152`/`#217` at `Δ = 5, 6`).
    3. Stability and uniqueness hold for `Δ ≥ 5k − 1` only (not at the boundary `Δ = 5k − 2`).
    4. Sharpness (`hairyKDelta_sharp`) covers the full `k ≥ 3, Δ ≥ 2k − 1` range.
- **Disclosure check:** Both the PR body and `README.md:49-60` state every part of this delta accurately. (Note: `proof/PROOF_A1.md` is missing from the commit, so paper-text disclosure could not be checked.)

### E. Provenance Honesty — **FAIL (MISSING REFERENCED VERIFICATION & CRITIQUE ARTIFACTS; UNSPECIFIED SESSIONS)**
- The PR body asserts:
  - *"Plan: fresh adversarial critique found the math sound, with the plan READY-AFTER-FIXES; the fixes were applied as binding errata."* — Neither `proof/CRITIQUE_KG.md` nor `proof/PLAN_KG_ERRATA.md` is committed, and no session identifier is named.
  - *"Fresh independent verify: **PASS**, with a from-scratch rebuild giving 33/33 identical `.olean` files, and tamper tests including 5k − 2 → 5k − 3 in every module that uses it."* — `audit/VERIFY_KG.md` is not committed, and no verifier session is named.
  - *"Submitting session's rebuild: 33/33 identical `.olean` files."* — `audit/REBUILD_SUBMITTER.md` cites `audit/HASHES.sha256`, `audit/OLEAN_HASHES_build.sha256`, `lean/axioms.out`, and `audit/vmhwm_submitter_rebuild.tsv`, none of which are committed in `3c746ac9`.
- Even though the Lean proof itself independently passes our verification, committing prose claims of completed independent verification, critique, errata, and hash matches while omitting all 16 underlying records (and session provenance) fails Checklist E and Checklist A.

---

## 4. Findings List

### Blocking Findings (Prevent Merge at Commit `3c746ac9`)
1. **[BLOCKING — B1: Checklist A Hard Gate / Check 7] Recorded verification outputs omitted from PR commit `3c746ac9`.**
   - `lean/axioms.out`, `audit/HASHES.sha256`, `audit/OLEAN_HASHES_build.sha256`, `audit/BUILD_REPORT.md`, `audit/BUILD_PROGRESS.md`, `audit/VERIFY_KG.md`, and `audit/vmhwm_submitter_rebuild.tsv` are all referenced by `README.md` and/or `audit/REBUILD_SUBMITTER.md`, yet none exist in commit `3c746ac9`. The PR ships axiom/type-audit commands (`lean/audit/CheckAxioms.lean`, `lean/audit/AuditTypes.lean`) without committed recorded outputs (`lean/axioms.out`) or hash manifests. Per Checklist A, a PR whose verification evidence is commands-without-output does not merge.
2. **[BLOCKING — B2: Check 9 / Check 4 / Check 8 / Checklist E] Proof, errata, critique, prior-work, and port-diff files omitted from PR commit `3c746ac9` (16 broken file references total).**
   - Missing files: `proof/PROOF_A1.md`, `proof/PLAN_KG_ERRATA.md`, `proof/CRITIQUE_KG.md`, `proof/PLAN_KG.md`, `proof/KGEN.md`, `audit/PRIOR_WORK.md`, `audit/PORT_DIFF_LOG.md`, and `tools/` (`tools/check_port_diff.py`).
   - Directly blocks Check 9 (cannot confirm `proof/PLAN_KG_ERRATA.md` exists or spot-check its fixes against Lean), prevents checking the paper-vs-Lean divergence against `proof/PROOF_A1.md`, prevents inspecting `audit/PRIOR_WORK.md` and `audit/VERIFY_KG.md`, and violates Checklist E (PR body claims prior critique/errata/independent-verify PASS without attaching those reports or naming sessions).

### Non-Blocking Findings
1. **[NON-BLOCKING — NB1: Host-dependent memory peak]** PR body and `README.md:112` report peak VmRSS `≤ 944.3 MiB` (under `1000 MiB`). On `dominic`, clean `replay_kg.py` runs peaked at `1022.5 MiB` (run 1, `KGen.SmallD_Bounds`) and `1041.6 MiB` (run 2, `KGen.SmallD_T0Bounds`). Expected host/allocator variation; note the host when reporting memory ceilings.
2. **[NON-BLOCKING — NB2: Hard-coded elan path in `lean/gen_setup.py:77`]** `if root.startswith("/home/box/.elan/toolchains"):` hard-codes the build machine's home path rather than `"/.elan/toolchains/" in root`. Compilation still succeeded on `dominic` (`/root/.elan/toolchains`), but transitive stdlib source lookup under `extra_src_cands` is skipped on other hosts.
3. **[NON-BLOCKING — NB3: Path typo in `audit/REBUILD_SUBMITTER.md:11`]** Writes `` `audit/CheckAxioms.lean` `` where the actual file path is `lean/audit/CheckAxioms.lean`.
4. **[NON-BLOCKING — NB4: Ported-files wording in `README.md:13-14`]** States that copied files' "proofs are unchanged", whereas `KGen/Defs.lean` generalizes `IsC6Free`/`matchingNumber_le_five` to `IsC2kFree`/`matchingNumber_le_two_k_sub_one`, `KGen/TutteBerge.lean` changes `delGraphApexJoinEquiv` from `private noncomputable def` to `noncomputable def`, and `CCKP43` was split into `CCKP43M/*` in Lean `module` mode. Committing `audit/PORT_DIFF_LOG.md` (part of B2) will document these cleanly.
5. **[NON-BLOCKING — NB5: Q3 comparator gap]** `v4.36.0` `leanexport` cannot read `v4.33.1`-built `.olean` headers (`incompatible header`); Q3 rests on fallback evidence only.
6. **[NON-BLOCKING — NB6: Stack merge order]** PR #220 is stacked on PR #217 (`02d4320a`), which is stacked on PR #214; merge must wait on #217 (and #214).

---

## 5. Remediation Required to Unblock Merge

The 33 Lean modules need **no mathematical changes**. To unblock merge on a follow-up commit (and after PR #217/#214 merge):
1. Commit the missing recorded-output and audit artifacts referenced by `README.md` and `audit/REBUILD_SUBMITTER.md` (`lean/axioms.out`, `audit/HASHES.sha256`, `audit/OLEAN_HASHES_build.sha256`, `audit/BUILD_REPORT.md`, `audit/BUILD_PROGRESS.md`, `audit/VERIFY_KG.md`, `audit/vmhwm_submitter_rebuild.tsv`, `audit/PRIOR_WORK.md`, `audit/PORT_DIFF_LOG.md`, `tools/check_port_diff.py`) and the referenced `proof/` artifacts (`proof/PROOF_A1.md`, `proof/PLAN_KG_ERRATA.md`, `proof/CRITIQUE_KG.md`, `proof/PLAN_KG.md`, `proof/KGEN.md`), verifying that every backticked path in `README.md` and `audit/REBUILD_SUBMITTER.md` resolves and matches commit hashes.
2. Update the PR body to state exact session provenance for each cited review/critique/verify gate (Checklist E).
3. Fix minor typo `audit/CheckAxioms.lean` → `lean/audit/CheckAxioms.lean` in `audit/REBUILD_SUBMITTER.md:11` (and optionally generalize `lean/gen_setup.py:77`).

---

**Scope & Stack Statement:** This verdict covers **PR #220 head `3c746ac9fa6d8e3333ba82e6a403212740909988` only**. Even once remediated and re-verified, merging PR #220 additionally waits on **PR #217** (and **PR #214** behind it).

VERDICT: FAIL
