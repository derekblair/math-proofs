# Independent Verification Report — Package LD7 (Theorem 1D: `k = 3`, `Δ ≥ 7`, `ω'₂(G) ≤ 5(Δ - 2)`)

- **Verifier role**: Fresh, independent verification session (`Gemini 4 Neon`, read-only on all workspace files except `STRC6/ld7/VERIFY_1D.md`, `STRC6/ld7/VERIFY_1D.md.sha256`, and `/tmp/ld7v/`).
- **Date**: 2026-11-29 (PST)
- **Lean toolchain**: `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` (`Lean v4.33.1`)
- **Runner**: `/workspace/research/STRC6/run_low_lean_candidate_v3.sh` (direct `lean` invocation, strictly sequential, `-j1 -M 3000 -s 65536`, `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ld7v"`).

---

## Section 1 — Source, Specification, and Upstream SHA-256 Integrity

All SHA-256 manifests were verified prior to copying `.lean` sources:

| Manifest | Scope | Result |
|---|---|---|
| `STRC6/ld7/HASHES.sha256` | 36 `LD7/*.lean` files (+ exact inventory `diff` against `src/LD7/*.lean`) | **PASS** (36/36 OK, 0 extra/missing `.lean`) |
| `STRC6/ld7/PROOF_1D_D7.md.sha256` | `PROOF_1D_D7.md` | **PASS** (OK) |
| `STRC6/ld7/PLAN_1D.md.sha256` | `PLAN_1D.md` | **PASS** (OK) |
| `STRC6/ld7/CRITIQUE_1D.md.sha256` | `CRITIQUE_1D.md` | **PASS** (OK) |
| `STRC6/ld8/HASHES.sha256` | 20 `src/LD8/*.lean` files | **PASS** (20/20 OK) |
| `STRC6/ld10/HASHES.sha256` | 6 `src/LD10/*.lean` files | **PASS** (6/6 OK) |
| `STRC6/ld3/HASHES.sha256` | 10 `src/LD3/*.lean` files | **PASS** (10/10 OK) |
| `STRC6/cckp43/HASHES.sha256` | 7 `src/CCKP43/*.lean` + `BUILD_REPORT.md` | **PASS** (8/8 OK) |

Additionally, `find /workspace/research/STRC6/ld7 -name '*.olean' -o -name '*.ilean' -o -name '*.c' -o -name '*.o'` returned **0 files** (no build artifacts inside `STRC6/ld7`).

---

## Section 2 — Clean Scratch Rebuild (`/tmp/ld7v/`) and `.olean` Hash Verification

Only `.lean` source files from `CCKP43` (7), `LD3` (10), `LD10` (6), `LD8` (20), and `LD7` (36) were copied into a fresh `/tmp/ld7v/{CCKP43,LD3,LD10,LD8,LD7}/` directory (verified 0 pre-existing `.olean` files). All **79 modules** were rebuilt strictly one at a time in DAG order with:
```bash
export LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ld7v"
/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600 \
  /home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean \
  -j1 -M 3000 -s 65536 -R /tmp/ld7v -o /tmp/ld7v/<Pkg>/<Module>.olean /tmp/ld7v/<Pkg>/<Module>.lean
```
No pre-existing `.olean` files from `/tmp/cckp43`, `/tmp/ld3`, `/tmp/ld10`, `/tmp/ld8`, or `/tmp/ld7` were on `LEAN_PATH` or accessed.

### Rebuild Summary

- **Packages compiled:** `CCKP43` (7/7), `LD3` (10/10), `LD10` (6/6), `LD8` (20/20), `LD7` (36/36) — **79/79 OK**.
- **Compiler diagnostics:** **0 errors, 0 warnings**, 0 `rc=75` retries, 0 `rc=137` retries (`need=600` sufficed for every module).
- **Per-module `LD7` compile times (seconds):**
  `Common2K2` (4s), `CaseU5_N43_D7` (5s), `CaseU5_N3_D7` (5s), `CaseU5_N2_Ord2_D7` (11s), `CaseU5_N2_Ord3_D7` (4s), `CaseU5_D7` (3s), `ExtR3_Conn` (2s), `ExtR3_Nbhd` (3s), `ExtR3_Tools` (2s), `CaseU1_D7` (4s), `CaseU0_Helpers_D7` (4s), `CaseU0_D7` (4s), `CaseU2_Helpers_D7` (4s), `CaseU2_K4K4` (4s), `CaseU2_Comp_D7` (3s), `CaseU2_D7` (4s), `CaseU3_K3_D7` (2s), `CaseU3_K4P_D7` (4s), `CaseU3_TriFree_Comp_D7` (5s), `CaseU3_TriFree_D7` (5s), `CaseU3_D7` (3s), `CaseU4_P3_Rules` (3s), `CaseU4_Classify` (17s), `CaseU4_Helpers_D7` (3s), `CaseU4_4K1_D7` (6s), `CaseU4_K2_D7` (6s), `CaseU4_P3_Sparse` (6s), `CaseU4_P3_Dense` (4s), `CaseU4_P3_K2_Helpers_D7` (4s), `CaseU4_P3_K2_Mid_D7` (6s), `CaseU4_P3_K2_2K1` (7s), `CaseU4_P3_D7` (2s), `CaseU4_D7` (1s), `Main` (2s), `Sanity` (5s), `Sanity_K4K4` (7s).

### Bit-for-Bit `.olean` Reproducibility Check

| Reference Manifest | Result |
|---|---|
| `STRC6/ld8/OLEAN_HASHES_build.sha256` vs `/tmp/ld7v/LD8/*.olean` | **PASS — 20/20 bit-for-bit identical** (`diff` empty) |
| `STRC6/ld7/OLEAN_HASHES_build.sha256` vs `/tmp/ld7v/LD7/*.olean` | **PASS — 36/36 bit-for-bit identical** (`diff` empty) |


---

## Section 3 — Axiom Audit, Static Hygiene, Critique Compliance, and Fork Audit

### 3.1 Exhaustive `#print axioms` Audit

We wrote an independent verification harness `/tmp/ld7v/AuditTypes.lean` (compiled via `run_low_lean_candidate_v3.sh 600` against `/tmp/ld7v`, `rc=0`) executing `#print axioms` on **117 declarations**:
- All **5** independent pure-Mathlib restatement theorems in `AuditTypes.lean` (`audit_theorem_1D_general`, `audit_theorem_1D_maxDegree`, `audit_theorem_1D_fin`, `audit_theorem_1D_sharp_all_ge7`, `audit_sharp_at_7`);
- All **3** headline theorems (`LD7.c6free_strongClique_le_d7`, `LD7.c6free_strongClique_le_maxDegree_d7`, `LD7.c6free_strongClique_le_fin_d7`);
- All **7** sharpness and non-vacuity theorems (`LD7.hairyK5Delta_d7`, `LD7.hairyK5Delta7_concrete`, `LD7.hairyK5Delta8_concrete`, `LD7.empty_graph_nonvacuity_d7`, `LD7.f1Witness6_d7`, `LD7.extR3_forbidden_nonvacuity_d7`, `LD7.k4dotK4_nonvacuity_d7`);
- **102** new intermediate and case-dispatch theorems across all 36 `LD7` modules (the remaining 13 public helper lemmas in `CaseU4_Classify` and `CaseU4_P3_Rules` are trivial projections/permutations transitively checked through `LD7.c6free_strongClique_le_d7`).

**Result:** **117/117 PASS.** Every single declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (`LD7.h7_superadditive` and `LD7.h7_mono` use only `[propext, Quot.sound]`; all other 115 use `[propext, Classical.choice, Quot.sound]`). Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms.

### 3.2 Static Hygiene & LOC Compliance

- **Forbidden-token grep** across `/workspace/research/STRC6/ld7/src/LD7/*.lean` (including comments and docstrings) for `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `opaque`, `unsafe`, `partial`, `set_option`, `interval_cases`, `ofReduceBool`, `trustCompiler`, `local instance`, `attribute [...instance]`, `import Mathlib$`, `Mathlib.Tactic`, `#eval`, `#reduce`: **0 matches**.
- **`#print` occurrences**: strictly confined to `Main.lean` (3), `Sanity.lean` (6), and `Sanity_K4K4.lean` (1).
- **Build artifacts in workspace**: `find /workspace/research/STRC6/ld7 -name '*.olean' -o -name '*.ilean' -o -name '*.c' -o -name '*.o'` returned **0 files**.
- **LOC ceiling (`MAJOR-1`)**: 36 modules totaling `10,452` LOC; max single file is `CaseU2_Helpers_D7.lean` at `401` LOC (`≤ 420` LOC across all 36 modules).
- **Instance hygiene (`DecidableRel` diamond check)**: `Main.lean` defines all three headline theorems outside `open scoped Classical` accepting the caller's `[DecidableRel G.Adj]`; `Sanity.lean` puts a computable `DecidableRel` only on `hairyK5Delta`, while `Sanity_K4K4.lean` declares zero `DecidableRel` instance on `k4dotK4Witness7` (avoiding any `Classical.propDecidable` diamond).
- *(Minor documentation note)*: In `BUILD_REPORT.md` §3 Table rows 9–10, the short role descriptions for `ExtR3_Tools` and `CaseU1_D7` were swapped relative to the actual source files (which match `BUILD_PROGRESS.md` lines 5–6 accurately: `ExtR3_Tools` holds Lemmas D6–D7 + Tool 2 disjointness, `CaseU1_D7` holds `h7` and `t ≤ 4`). This is purely cosmetic in the report table and does not affect any Lean code or theorem.

### 3.3 `CRITIQUE_1D.md` Compliance Check

| Item | Requirement | Observed in `STRC6/ld7` | Status |
|---|---|---|---|
| `MAJOR-1` | Split modules upfront (`≤ ~420` LOC, `≤ ~250` MB RSS); `CaseU4_P3_D7` must not import `LD10.CaseU4_K3` or `LD8.CaseU4_D8` | 36 modules, max `401` LOC; `CaseU4_P3_D7.lean` imports only `LD7.CaseU4_K2_D7`, `LD7.CaseU4_P3_Sparse`, `LD7.CaseU4_P3_Dense`, `LD7.CaseU4_P3_K2_2K1`; `CaseU4_D7.lean` is a 37-LOC thin dispatcher | **PASS** |
| `MAJOR-2` | Complete `U4P3Ctx` fields (`hrx_le`, `hpq`/`hpr`/`hqr`, `hdisj_UC`, `hI₀`, `hU_card`), subtraction-free `P3`, and public `c6free_nr_disjoint_of_ge3_ge2` | All fields present in `CaseU4_P3_Rules.lean`; `u4_p3_rule_P3` uses subtraction-free `2 + |N_q ∩ U| + |H_u ∩ I₀| ≤ 8`; `c6free_nr_disjoint_of_ge3_ge2` exported publicly in `ExtR3_Tools.lean` | **PASS** |
| `MINOR-1` | Derive `f a ≤ 3` directly from `4 * f a ≤ 15` in `CaseU5_N43_D7` | `CaseU5_N43_D7.lean` derives `f a ≤ 3` directly via `omega` from `4 * f a ≤ 15` | **PASS** |
| `MINOR-2` | Correct `(r_i, c, a, b)` pair order for `HasU52K2_d7` in `CaseU5_N2_Ord2_D7` | `CaseU5_N2_Ord2_D7.lean:313` instantiates `HasU52K2_d7` with `(r, c, a, b)` | **PASS** |
| `MINOR-3` | Direct `hTB` parameter on `case_U_eq_{2..5}_d7` in `Main.lean` | `case_U_eq_{2,3,4,5}_d7` all take `hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5` directly; `Main.lean` passes `hTB` directly | **PASS** |
| `MINOR-4` | Concrete sentinel `.olean` checks in `replay.sh` | `replay.sh` checks `/tmp/cckp43/CCKP43/{Defs,Claim46_Main}.olean`, `/tmp/ld3/LD3/Main.olean`, `/tmp/ld10/LD10/Main.olean`, `/tmp/ld8/LD8/{Main,Sanity}.olean` | **PASS** |

### 3.4 Audit of Every Fork & `BUILD_PROGRESS.md` Deviation Against Origin

Every forked helper and architectural deviation recorded in `BUILD_PROGRESS.md` was compared directly against its read-only upstream origin (`LD3`, `LD10`, `LD8`):

| # | `LD7` Declaration & File | Upstream Origin | Comparison / Soundness Check |
|---|---|---|---|
| 1 | `two_le_nonEdgeCount_of_nonAdj_d7` (`CaseU5_N43_D7.lean`) | `LD8/CaseU5_N43.lean:35–50` | Verbatim local fork avoiding loading `LD8.CaseU5_N43` `.olean`. Zero weakening. |
| 2 | `u5_degIn_le_of_nonAdj_pair_d7`, `u5_degIn_le3_of_nonAdj_d7`, `hasU5P3W_d7_of_pair`, `u5_N2_extract_AB_d7` (`CaseU5_N2_Ord2_D7.lean`) | `LD8/CaseU5_N2.lean:13–102` | Verbatim forks except `hasU5P3W_d7_of_pair` properly tightens `+ 5` (`Δ = 8`) to `+ 4` (`Δ = 7`) matching `HasU5P3W_d7`. Zero weakening. |
| 3 | `card_edgeFinset_eq_sum_components_d7` & `P₄`-partition in `extR3_conn_edges_le_pred` (`ExtR3_Conn.lean`) | `LD8/P5Free.lean:45–100` (private) & `LD8/P5FreeConn.lean:201–312` | Promoted private component edge-sum helper verbatim; `P₄` partition tightened from `|E(S₀)| ≤ 4` to `|E(S₀)| ≤ 3` via `extR3_four_set_edges_le_three` to prove `|E(K)| + 1 ≤ m`. Zero weakening. |
| 4 | `c6free_nr_disjoint_of_ge3_ge2` (`ExtR3_Tools.lean`) | Local `have hA_disj` in `LD8/CaseU_Le2_Tools.lean:35–80` | Promoted to public lemma per `CRITIQUE_1D.md` `MAJOR-2`. Exact same $C_6$ argument. Zero weakening. |
| 5 | `strongAdj_disjoint_pair_d7` (`CaseU4_P3_Rules.lean`) | Private `strongAdj_disjoint_pair` in `LD10/CaseU4_K3.lean:179–200` | Verbatim statement (adds explicit `[Fintype V]`). Zero weakening. |
| 6 | Local `≤ 420` LOC splits (`CaseU5_N3_D7`, `CaseU0_Helpers_D7`, `CaseU2_Helpers_D7`, `CaseU2_Comp_D7`, `CaseU3_K4P_D7`, `CaseU3_TriFree_Comp_D7`, `CaseU4_Helpers_D7`, `CaseU4_P3_K2_Helpers_D7`, `CaseU4_P3_K2_Mid_D7`) | Planned modules in `PLAN_1D.md` / `CRITIQUE_1D.md` `MAJOR-1` | Pure structural factorization of internal helpers; zero hypotheses added to any barrier theorem (`case_U_le_1_d7`, `case_U_eq_{2..5}_d7`). |
| 7 | `CaseU3_D7.lean` alternative split (`7 ≤ |E(H-U)|` via `LD8.classify_five_vert_ge7_edges` + `K₄+pendant` / `K₂∨3K₁` vs. `|E(H-U)| ≤ 6`) | `PROOF_1D_D7.md` §5 (`|E(H-U)| ≤ 7` directly via `h7(2)`) | Mathematically sound alternative route for the same `case_U_eq_3_d7` theorem statement: `7 ≤ |E(H-U)|` is handled cleanly by `LD8.exists_unique_comp_five_of_del_ge7` + `classify_five_vert_ge7_edges` (`K₄+pendant` refuted directly in `CaseU3_K4P_D7`; `K₂∨3K₁` yields 5-VC with `|E(H-U')| = 0` closed by `case_U_eq_5_d7_of_del0`; `F₁`/`F₂` impossible by `extR3_forbidden_d7`); `|E(H-U)| ≤ 6` splits into triangle vs. triangle-free (`CaseU3_K3_D7`, `CaseU3_TriFree_D7`). Exact same hypotheses on `case_U_eq_3_d7`, zero weakening. |
| 8 | `Main.lean` & `Sanity.lean` | `LD8/Main.lean` & `LD8/Sanity.lean` | Threshold lowered `8 ≤ Δ` → `7 ≤ Δ`; `U.card ≤ 2` split into `U.card ≤ 1` (`case_U_le_1_d7`) and `U.card = 2` (`case_U_eq_2_d7`); `Sanity.lean` adds `hairyK5Delta7_concrete`, `extR3_forbidden_nonvacuity_d7`, plus `Sanity_K4K4.lean` for `k4dotK4_nonvacuity_d7`. Zero weakening. |

---

## Section 3b — Full Source Audit of Intermediate Finite-Classification Lemmas (All 36 `LD7` Modules)

Every `.lean` file in `/workspace/research/STRC6/ld7/src/LD7/` (all 36 modules) was read in full and verified against `PROOF_1D_D7.md` to confirm that fast-compiling lemmas are **non-vacuous**, **non-trivially stated**, and carry the exact hypotheses/conclusions required downstream.

### Barrier 1 (`|U| = 5` and `ExtR3`-freeness: `Common2K2`, `CaseU5_*_D7`)
- `Common2K2.lean`: `twoK2_C6` and `twoK2_trigger` accurately encode Lemma D1 (`2K2₇`); `comp_tri_C6` and `comp_tri_trigger` accurately encode Lemma D16 Rule M4. All 6 cycle vertices are proved pairwise distinct across disjoint `U, I₀` and all 6 edges are proved in `G`.
- `CaseU5_N43_D7.lean`, `CaseU5_N3_D7.lean`, `CaseU5_N2_Ord2_D7.lean`, `CaseU5_N2_Ord3_D7.lean`: Complete proof of Lemma D2 across `|N(c)| ∈ {4, 3, 2}` (all three orderings). `HasU5P3W_d7`, `HasU5P3U_d7`, `HasU52K2_d7` match `PROOF_1D_D7.md` §2.2 thresholds verbatim (`Ma + Mb ≤ dc + 4`, `Ma ≤ 4, Mb ≤ 5`).
- `CaseU5_D7.lean`: `u5_algebraic_d7`, `case_U_eq_5_d7_of_del0`, `case_U_eq_5_d7`, `IsExtR3Free`, `isExtR3Free_induce`, and `extR3_forbidden_d7` (`7 ≤ Δ → (∀ v, G.degree v ≤ Δ) → IsC6Free G → 5*Δ - 9 ≤ S.card → IsExtR3Free H`). Non-vacuity of `IsExtR3Free` and `extR3_forbidden_d7` is explicitly witnessed in `Sanity.lean` (`f1Witness6_d7`, `extR3_forbidden_nonvacuity_d7`).

### Barrier 2 (`ExtR3` Neighborhood / `P₃`-Clique Tools & `|U| ≤ 1`: `ExtR3_*`, `CaseU1_D7`, `CaseU0_*_D7`)
Because these modules compiled in `2–4 s` each, each theorem signature and proof was audited line by line:
- **`ExtR3_Conn.lean` (Lemma D5(1)–(2))**:
  - `extR3_four_set_edges_le_three`: assumes only `IsExtR3Free F`, `S₀ ⊆ F.neighborFinset v`, `S₀.card = 4`, and concludes `(F.induce S₀).edgeFinset.card ≤ 3` (proved cleanly by adding the 4 star edges from `v` into `S₀` to get `≥ 8` edges on `insert v S₀` of size 5, contradicting `IsExtR3Free`).
  - `extR3_conn_edges_le_pred`: assumes `IsC6Free F`, `IsExtR3Free F`, `ConnectedComponent` `K` of `F[N_F(v)]` with `|K| ≠ 3`, and proves `|E(K)| + 1 ≤ |K|` via `|K| ∈ {1, 2}`, `|K| = 4` (`extR3_four_set_edges_le_three`), `|K| ≥ 5` $P_4$-free (`LD8.conn_p4free_edges_le_pred`), and `|K| ≥ 5` with $P_4$ (every outside vertex has degree 1 into the middle pair). Non-vacuous and exact.
- **`ExtR3_Nbhd.lean` (Lemma D5(3))**:
  - `extR3_nbhd_edges_le_of_not_dvd3`: `IsC6Free F → IsExtR3Free F → (F.neighborFinset v).card % 3 ≠ 0 → |E(F[N_F(v)])| + 1 ≤ |N_F(v)|`.
  - `extR3_nbhd_edges_le_six`: `IsC6Free F → IsExtR3Free F → |N_F(v)| = 6 → |E(F[N_F(v)])| ≤ 5 ∨ (|E(F[N_F(v)])| = 6 ∧ ∃ T₁ T₂, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = N_F(v) ∧ T₁.card = 3 ∧ T₂.card = 3 ∧ K₃(T₁) ∧ K₃(T₂))`.
  - Fast 3 s compile is explained cleanly by the abstract `[Fintype U]` + injection refactoring documented in `BUILD_PROGRESS.md` (eliminating subtype `whnf` diamonds), NOT by any shortcut or vacuity.
- **`ExtR3_Tools.lean` (Lemmas D6–D7 + Tool 2)**:
  - `c6free_nr_disjoint_of_ge3_ge2`: `IsC6Free F`, `r₁ ≠ r₂`, `r₁, r₂ ∉ insert v N_F(v)`, `3 ≤ |A(r₁)|`, `2 ≤ |A(r₂)|` $\implies$ `Disjoint (A r₁) (A r₂)`.
  - `extR3_nr_indep` (Lemma D6(1)): `IsExtR3Free F`, `r ∉ insert v N_F(v)`, `3 ≤ |A(r)|` $\implies$ `∀ x ∈ A(r), ∀ y ∈ A(r), ¬ F.Adj x y` (proved by constructing `LD8.ContainsF2` on `{v, r, x, y, z}`).
  - `extR3_k3_cap` (Lemma D6(2)): `IsExtR3Free F`, `r ∉ insert v N_F(v)`, `T ⊆ N_F(v)` a triangle $\implies$ `|N_F(r) ∩ T| ≤ 1` (2 neighbors yield 8 edges on `{v, r} ∪ T`, contradicting `IsExtR3Free`).
  - `c6free_p3_clique_nr_bound` (Lemma D7): `IsC6Free F`, `∀ r ∈ R, r ∉ insert v N_F(v)`, `IsP3Clique F R Q` (`Q ⊆ R` and every distinct `r₁, r₂ ∈ Q` share a common neighbor `r₃ ∈ R \ {r₁, r₂}`), `∀ r ∈ Q, |A(r)| ≤ M` $\implies$ `∑ r ∈ Q, |A(r)| ≤ max Q.card M`. Exact match to `PROOF_1D_D7.md` Lemma D7; non-vacuous.
- **`CaseU1_D7.lean`, `CaseU0_Helpers_D7.lean`, `CaseU0_D7.lean` (Lemma D8 & Theorem D9)**:
  - `h7 = (0, 3, 7, 14, 18, 25)` with `h7_superadditive` and `h7_mono`.
  - `c6free_extR3_le9_edges_le_18` (`t = 4`), `c6free_extR3_le11_edges_le_25` (`t = 5`, supported by `four_vert_ge5_p3clique`, `d5_R5_6edges_nr_le_10`, `d5_R5_7edges_nr_le_8`), `c6free_extR3_card_edges_le_h7` (`∀ t ≤ 5, |W| ≤ 2t+1 → |E(F)| ≤ h7 t`), `delGraph_edges_le_h7`, and `case_U_le_1_d7`. All branches match `PROOF_1D_D7.md` §3.3–3.4 faithfully.

### Barrier 3 (`|U| = 2` and `K₄·K₄` Characterization: `CaseU2_*`)
- **`CaseU2_Helpers_D7.lean` & `CaseU2_K4K4.lean` (Lemma D10)**:
  - `extR3_compl_cap_one` (a non-neighbor `r` of `v` cannot hit all 3 vertices of a triangle? Specifically, when `|A(r)| = 3` and `x ∈ N \ A(r)`, handles `F₂`), `extR3_indep_compl_edges_le`, `four_vert_edges3_classify` (every 4-vertex 3-edge graph is a triangle, star `K₁,₃`, or `P₄`).
  - `IsK4DotK4 F`: `∃ v₀ T₁ T₂, v₀ ∉ T₁ ∧ v₀ ∉ T₂ ∧ Disjoint T₁ T₂ ∧ T₁.card = 3 ∧ T₂.card = 3 ∧ (∀ x ∈ T₁, F.Adj v₀ x) ∧ (∀ x ∈ T₂, F.Adj v₀ x) ∧ (∀ x ∈ T₁, ∀ y ∈ T₁, x ≠ y → F.Adj x y) ∧ (∀ x ∈ T₂, ∀ y ∈ T₂, x ≠ y → F.Adj x y)`.
  - `c6free_extR3_le7_ge12_is_K4dotK4`: `IsC6Free F → IsExtR3Free F → Fintype.card W ≤ 7 → 12 ≤ F.edgeFinset.card → Fintype.card W = 7 ∧ IsK4DotK4 F`. Matches Lemma D10 verbatim with zero extra hypotheses (does not even require `Δ ≤ 7` because `|W| ≤ 7` already gives `deg ≤ 6`).
  - **Non-vacuity explicitly verified**: `Sanity_K4K4.k4dotK4_nonvacuity_d7` constructs a concrete 7-vertex, 12-edge simple graph `k4dotK4Witness7 : SimpleGraph (Fin 7)`, proves `IsC6Free`, `IsExtR3Free`, and `edgeFinset.card = 12`, and applies `c6free_extR3_le7_ge12_is_K4dotK4` directly to conclude `IsK4DotK4 k4dotK4Witness7`.
- **`CaseU2_Comp_D7.lean` & `CaseU2_D7.lean` (Theorem D11)**:
  - `exists_unique_comp_le7_of_del_ge12` extracts the unique component `C₀` of `H - U` (`|C₀| ≤ 7`, `12 ≤ |E(H[C₀])|`).
  - `k4dotk4_extract_data_d7` applies `c6free_extR3_le7_ge12_is_K4dotK4` and explicitly proves `hno_cross : ∀ x ∈ T₁, ∀ y ∈ T₂, ¬ H.Adj x y` (from `IsC6Free` on `{v₀, T₁, T₂}`) and exact `|E(H[C₀])| = 12`, filling in the non-adjacency between `T₁` and `T₂` omitted from `IsK4DotK4`.
  - `u2_k4dotk4_contra_d7` and `case_U_eq_2_d7` derive `deg_H(uᵢ) = 7 = deg_G(uᵢ)`, `k4_cap_one_in_extR3`, and apply verified `LD10.u4_k3_claimC_Uge2_clique` + `LD10.u4_k3_claimA_nonempty_C0_nbr` on `T₁, T₂` to obtain a clean contradiction.

### Barrier 4 (`|U| = 3`: `CaseU3_*_D7`)
- `CaseU3_K3_D7.lean`, `CaseU3_K4P_D7.lean`, `CaseU3_TriFree_Comp_D7.lean`, `CaseU3_TriFree_D7.lean`, `CaseU3_D7.lean`: Exhaustively handle `Δ ≥ 8` (`LD8.case_U_eq_3_d8`), `Δ = 7 ∧ 7 ≤ |E(H-U)|` (`K₄+pendant`, `K₂∨3K₁`, `F₁`/`F₂`), `Δ = 7 ∧ |E(H-U)| ≤ 6` with triangle (`u3_k3_sub_contra_d7`), and triangle-free (`u3_trifree_d7` → 5-VC or `C₅` + `K₃,₃`). All intermediate lemmas (`trifree_edges_le_two_d7`, `trifree_edges_le_four_d7`, `exists_trifree_comp_five_d7`, `c5_2reg_extract_d7`) are non-vacuous and sound.

### Barrier 5 (`|U| = 4`: `CaseU4_*`)
- `CaseU4_P3_Rules.lean`: `U4P3Ctx` includes all required `MAJOR-2` fields; Rules `M1–M3`, `P1–P3`, `P5`, and `u4_c0_edge_cx0_deg_contra` are faithfully formalized with subtraction-free `P3`.
- `CaseU4_Classify.lean`: `FourVertClass` and `classify_four_vert_le4` exhaustively classify every 4-vertex graph with `≤ 4` edges into the exact 9 isomorphism types (`4K₁`, `K₂+2K₁`, `2K₂`, `P₃+K₁`, `K₃+K₁`, `K₁,₃`, `P₄`, `C₄`, `paw`).
- `CaseU4_Helpers_D7.lean`, `CaseU4_4K1_D7.lean`, `CaseU4_K2_D7.lean`, `CaseU4_P3_Sparse.lean`, `CaseU4_P3_Dense.lean`, `CaseU4_P3_K2_Helpers_D7.lean`, `CaseU4_P3_K2_Mid_D7.lean`, `CaseU4_P3_K2_2K1.lean`, `CaseU4_P3_D7.lean`, `CaseU4_D7.lean`: Cover `compHalfSum = 0`, `eC₀ = 0`, `eC₀ = 1` (all 9 classes via `u4_eC0_le1_d7`), `eC₀ = 2` (all 9 classes via `u4_4k1_p3_d7`, `u4_p3_k2_2k1_d7`, `u4_p3_2k2_d7`, `u4_p3_p3_k1_d7`, `u4_p3_p4_d7`, `u4_p3_k3_k1_d7`, `u4_p3_k13_d7`, `u4_p3_c4_d7`, `u4_p3_paw_d7`), `K₃` (`LD10.case_U_eq_4_k3_killer`), and `8 ≤ Δ` (`LD8.case_U_eq_4_d8`). Sound and complete.

---

## Section 4 — Statement Fidelity (Side-by-Side Comparison with Theorem 1D)

### 4.1 Exact Elaborated Signatures (Verbatim from `/tmp/ld7v/AuditTypes.lean`)

```lean
@LD7.c6free_strongClique_le_d7 :
  ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj] {Δ : ℕ},
  7 ≤ Δ →
    G.maxDegree ≤ Δ →
      (¬∃ u p, p.IsCycle ∧ p.length = 6) →
        ∀ (C : Finset (Sym2 V)),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
                G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card ≤ 5 * Δ - 10

@LD7.c6free_strongClique_le_maxDegree_d7 :
  ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj],
  7 ≤ G.maxDegree →
    (¬∃ u p, p.IsCycle ∧ p.length = 6) →
      ∀ (C : Finset (Sym2 V)),
        (∀ e ∈ C, e ∈ G.edgeSet) →
          (∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
              G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
            C.card ≤ 5 * G.maxDegree - 10

@LD7.c6free_strongClique_le_fin_d7 :
  ∀ {N Δ : ℕ} (G : SimpleGraph (Fin N)) [inst : DecidableRel G.Adj],
  7 ≤ Δ →
    G.maxDegree ≤ Δ →
      (¬∃ u p, p.IsCycle ∧ p.length = 6) →
        ∀ (C : Finset (Sym2 (Fin N))),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet),
                G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card ≤ 5 * Δ - 10

LD7.hairyK5Delta_d7 :
  ∀ (Δ : ℕ), 7 ≤ Δ →
    (LD7.hairyK5Delta Δ).maxDegree = Δ ∧
      (¬∃ u p, p.IsCycle ∧ p.length = 6) ∧
        (∀ e ∈ LD7.hairyK5DeltaEdges Δ, e ∈ (LD7.hairyK5Delta Δ).edgeSet) ∧
          (∀ e₁ ∈ LD7.hairyK5DeltaEdges Δ, ∀ e₂ ∈ LD7.hairyK5DeltaEdges Δ,
              ∀ (he₁ : e₁ ∈ (LD7.hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (LD7.hairyK5Delta Δ).edgeSet),
                (LD7.hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
            (LD7.hairyK5DeltaEdges Δ).card = 5 * Δ - 10 ∧
              (LD7.hairyK5DeltaEdges Δ).card ≤ 5 * (LD7.hairyK5Delta Δ).maxDegree - 10

LD7.hairyK5Delta7_concrete :
  (LD7.hairyK5Delta 7).maxDegree = 7 ∧
  (LD7.hairyK5DeltaEdges 7).card = 25 ∧
  (LD7.hairyK5DeltaEdges 7).card ≤ 5 * (LD7.hairyK5Delta 7).maxDegree - 10

LD7.hairyK5Delta8_concrete :
  (LD7.hairyK5Delta 8).maxDegree = 8 ∧
  (LD7.hairyK5DeltaEdges 8).card = 30 ∧
  (LD7.hairyK5DeltaEdges 8).card ≤ 5 * (LD7.hairyK5Delta 8).maxDegree - 10
```

### 4.2 Side-by-Side Comparison Against Mathematical Theorem 1D

| Mathematical Component of Theorem 1D | Lean Elaborated Formulation (`LD7`) | Assessment |
|---|---|---|
| Finite simple graph $G = (V, E)$ | `{V : Type u_1} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]` (universe-polymorphic, arbitrary finite vertex type, caller's decidable adjacency) | **EXACT** |
| $\Delta \ge 7$ and $\Delta(G) \le \Delta$ | `7 ≤ Δ` and `G.maxDegree ≤ Δ` (and `7 ≤ G.maxDegree` in `_maxDegree_d7`) | **EXACT** |
| $G$ is $C_6$-free | `¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6` (pure Mathlib `SimpleGraph.Walk.IsCycle` of length 6) | **EXACT** |
| Strong clique $C \subseteq E(G)$ (edges pairwise at distance $\le 2$ in $L(G)$) | `C : Finset (Sym2 V)`, `∀ e ∈ C, e ∈ G.edgeSet`, `∀ e₁ ∈ C, ∀ e₂ ∈ C, ∀ he₁ he₂, G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2` (pure Mathlib `SimpleGraph.lineGraph.edist`) | **EXACT** |
| Upper bound $|C| \le 5(\Delta - 2)$ | `C.card ≤ 5 * Δ - 10` (for `7 ≤ Δ`, `5 * Δ ≥ 35 ≥ 10`, so `ℕ` subtraction never truncates and `5 * Δ - 10 = 5 * (Δ - 2)` identically) | **EXACT (no `ℕ`-subtraction trap)** |
| Pure Mathlib head symbols (zero custom defs in headline) | Only Lean/Mathlib symbols (`Fintype`, `SimpleGraph`, `DecidableRel`, `maxDegree`, `Walk.IsCycle`, `Finset`, `Sym2`, `edgeSet`, `lineGraph`, `edist`, `Nat`); zero `CCKP43`/`LD3`/`LD10`/`LD8`/`LD7` symbols | **EXACT** |
| No extra hypotheses / no vacuity | Zero hidden hypotheses (`Nonempty`, `DecidableEq`, `Connected`, `NeZero`, etc.); instantiated on `Fin 0` (`empty_graph_nonvacuity_d7`), `Fin 6` (`f1Witness6_d7`), `Fin 20` (`Δ = 7`, `|C| = 25`), `Fin 25` (`Δ = 8`, `|C| = 30`), and `∀ Δ ≥ 7` (`hairyK5Delta_d7`) | **EXACT** |
| Sharp for EVERY $\Delta \ge 7$ including $\Delta = 7$ | `hairyK5Delta_d7` constructs a concrete `Fin (5 * (Δ - 3))` $C_6$-free graph (`K₅` + `Δ - 4` pendant leaves per core vertex) with `maxDegree = Δ`, strong clique of size `5 * Δ - 10 = 5 * (Δ - 2)` for every `Δ ≥ 7`; `hairyK5Delta7_concrete` confirms `maxDegree = 7`, `card = 25 = 5*(7-2)` | **EXACT** |

### 4.3 Independent Pure-Mathlib Verification (`AuditTypes.lean`)

In `/tmp/ld7v/AuditTypes.lean`, we independently wrote pure-Mathlib theorems expressing the upper bound directly as `C.card ≤ 5 * (Δ - 2)` (`audit_theorem_1D_general`, `audit_theorem_1D_maxDegree`, `audit_theorem_1D_fin`) and existential sharpness as `∀ Δ : ℕ, 7 ≤ Δ → ∃ N G inst C, G.maxDegree = Δ ∧ C₆-free ∧ strong-clique ∧ C.card = 5 * (Δ - 2)` (`audit_theorem_1D_sharp_all_ge7`, `audit_sharp_at_7`), using ZERO `CCKP43`/`LD3`/`LD10`/`LD8`/`LD7` symbols in their types, and proved all five directly from `LD7.Main` and `LD7.Sanity` (`rc = 0`, axioms `[propext, Classical.choice, Quot.sound]`).

---

## Section 5 — Tamper Tests (on `/tmp/ld7v/tamper/` Copies Only)

All 14 tamper mutations were applied strictly to isolated copies under `/tmp/ld7v/tamper/` (leaving `/workspace/research/STRC6/ld7/` and the clean `/tmp/ld7v/{CCKP43,LD3,LD10,LD8,LD7}/` rebuild untouched) and checked sequentially via `run_low_lean_candidate_v3.sh 600` (`LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/ld7v"`):

| ID | Source File Copy | Mutation | Exit Code / Result | Observed Compiler / Audit Diagnostic |
|---|---|---|---|---|
| **T1** | `Main.lean` (`T1_Main_5to4.lean`) | Bound `5 * Δ - 10` → `4 * Δ - 10` in `c6free_strongClique_le_d7` | `rc=1` (**REJECTED**) | `L65`: Type mismatch (`C.card ≤ 5 * Δ - 10` vs. expected `C.card ≤ 4 * Δ - 10`) |
| **T2** | `Main.lean` (`T2_Main_d6.lean`) | `7 ≤ Δ` → `6 ≤ Δ` in `c6free_strongClique_le_d7_cl` & `c6free_strongClique_le_d7` | `rc=1` (**REJECTED**) | `L32, L34`: Application type mismatch (`hΔ : 6 ≤ Δ` vs. expected `7 ≤ Δ`) |
| **T3a** | `CaseU5_D7.lean` (`T3a_CaseU5_d6.lean`) | `7 ≤ Δ` → `6 ≤ Δ` in `case_U_eq_5_d7_of_del0` & `case_U_eq_5_d7` | `rc=1` (**REJECTED**) | `L89`: `omega could not prove the goal` (`2K2₇` / `P₃` arithmetic breaks at `Δ = 6`) |
| **T3b** | `CaseU0_D7.lean` (`T3b_CaseU0_d6.lean`) | `7 ≤ Δ` → `6 ≤ Δ` in `case_U_le_1_d7` | `rc=1` (**REJECTED**) | `L275`: `omega could not prove the goal` (`Δ = 7` split fails at `Δ = 6`) |
| **T3c** | `CaseU2_D7.lean` (`T3c_CaseU2_d6.lean`) | `7 ≤ Δ` → `6 ≤ Δ` in `case_U_eq_2_d7` | `rc=1` (**REJECTED**) | `L311`: `omega could not prove the goal` (`Δ = 7` split fails at `Δ = 6`) |
| **T3d** | `CaseU3_D7.lean` (`T3d_CaseU3_d6.lean`) | `7 ≤ Δ` → `6 ≤ Δ` in `case_U_eq_3_d7` | `rc=1` (**REJECTED**) | `L102`: `omega could not prove the goal` (`Δ = 7` split fails at `Δ = 6`) |
| **T3e** | `CaseU4_D7.lean` (`T3e_CaseU4_d6.lean`) | `7 ≤ Δ` → `6 ≤ Δ` in `case_U_eq_4_d7` | `rc=1` (**REJECTED**) | `L25`: `omega could not prove the goal` (`Δ = 7` split fails at `Δ = 6`) |
| **T3f** | `CaseU4_P3_D7.lean` (`T3f_CaseU4_P3_S24.lean`) | `S.card ≤ 25` → `S.card ≤ 24` in `case_U_eq_4_eC0_le_two_d7` | `rc=1` (**REJECTED**) | `L106`: Type mismatch (`S.card ≤ 25` vs. expected `S.card ≤ 24`) |
| **T4** | `Main.lean` (`T4_Main_drop_hC6.lean`) | Drop `hC6_raw` hypothesis from `c6free_strongClique_le_d7` | `rc=1` (**REJECTED**) | `L56`: Unknown identifier `hC6_raw`; downstream corollaries fail typecheck |
| **T5** | `Main.lean` (`T5_Main_sorry.lean`) | Replace body of `c6free_strongClique_le_d7` with `sorry` | `rc=0` (**FLAGGED**) | `L46: warning: declaration uses 'sorry'`; `#print axioms` flags `sorryAx` on all 3 headline theorems; static hygiene grep matches `L57: sorry` |
| **T6a** | `ExtR3_Tools.lean` (`T6a_ExtR3_nr_indep_weaken.lean`) | Weaken `3 ≤ \|A(r)\|` → `2 ≤ \|A(r)\|` in `extR3_nr_indep` | `rc=1` (**REJECTED**) | `L76`: `omega could not prove the goal` (cannot extract 3rd neighbor `z ∈ A(r) \ {x, y}`) |
| **T6b** | `ExtR3_Tools.lean` (`T6b_ExtR3_p3clique_weaken.lean`) | Tighten `max Q.card M` → `M` in `c6free_p3_clique_nr_bound` | `rc=1` (**REJECTED**) | `L263–264`: Type mismatch & unsolved goals (`Q.card` cannot be bounded by `M`) |
| **T6c** | `CaseU2_K4K4.lean` (`T6c_CaseU2_K4K4_weaken.lean`) | Weaken `12 ≤ F.edgeFinset.card` → `11 ≤ F.edgeFinset.card` in `c6free_extR3_le7_ge12_is_K4dotK4` | `rc=1` (**REJECTED**) | `L76, L180`: `omega could not prove the goal` (`n = 6` and `n = 7, d = 4` branches fail) |
| **T6d** | `CaseU1_D7.lean` (`T6d_CaseU1_18to17.lean`) | Tighten `F.edgeFinset.card ≤ 18` → `≤ 17` in `c6free_extR3_le9_edges_le_18` | `rc=1` (**REJECTED**) | `L153`: `omega could not prove the goal` (`d = 4` branch fails) |

**Tamper Suite Result:** **14/14 PASS** (13 rejected by Lean with `rc=1`; 1 `sorry` injection immediately flagged by compiler warning, `#print axioms` `sorryAx`, and static hygiene grep).

### Post-Verification Workspace Integrity Check

- Re-verified `STRC6/ld7/HASHES.sha256` (36/36 OK), `PROOF_1D_D7.md.sha256` / `PLAN_1D.md.sha256` / `CRITIQUE_1D.md.sha256` (3/3 OK), and upstream `ld8`/`ld10`/`ld3`/`cckp43` `HASHES.sha256` (all OK).
- Confirmed **0** `.olean`/`.ilean`/`.c`/`.o` files in `/workspace/research/STRC6/ld7`.

---

Verdict: PASS
