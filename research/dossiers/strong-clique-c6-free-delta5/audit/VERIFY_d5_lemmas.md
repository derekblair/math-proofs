# Independent Verification Report: Lean 4 Extra $\Delta = 5$ ($T = 16$) $C_6$-Free Lemmas (`STRC6/d5_lemmas/`)

- **Date:** 2026-11-28 (PST)
- **Role:** Independent Fresh Verifier (read-only audit per [BRIEF_D5LEMVERIFY.md](file:///workspace/research/STRC6/BRIEF_D5LEMVERIFY.md) and [PLAN.md §4.2](file:///workspace/research/STRC6/d5_lemmas/PLAN.md#L725-L744))
- **Target:** [BoundsD5.lean](file:///workspace/research/STRC6/d5_lemmas/BoundsD5.lean), [OPathFreeD5.lean](file:///workspace/research/STRC6/d5_lemmas/OPathFreeD5.lean), [Swap01D5.lean](file:///workspace/research/STRC6/d5_lemmas/Swap01D5.lean), [ProfileSortD5.lean](file:///workspace/research/STRC6/d5_lemmas/ProfileSortD5.lean) (candidate build report: [BUILD_REPORT.md](file:///workspace/research/STRC6/d5_lemmas/BUILD_REPORT.md), frozen manifest: [HASHES.sha256](file:///workspace/research/STRC6/d5_lemmas/HASHES.sha256))
- **Strict Epistemic Scope:** This verification certifies **ONLY** the four Lean 4 prerequisite modules in `STRC6/d5_lemmas/` (case-split bounds, `(e1)` $P_3$-freeness and $72 \to 59$ reduction, `(a1)` `swap01` anchor orientation, corrected `(c1)` profile enumeration, invariant-preserving `SB1`/`SB2` sorting, and live plug-in to `Soundness.sorted_witness_sat_cnfGen_base`). **No $\Delta = 5$ global strong-clique upper bound is claimed**; no SAT or `cake_lpr` runs were performed, and the 59 open `(n, r0)` cells remain open.

---

## 1. Hashes, Upstream Immutability & Static Hygiene

### 1.1 Checksum & Read-Only Integrity Audit
All builder claims were treated as unverified and independently recomputed:

- **`d5_lemmas/PLAN.md.sha256`:** `sha256sum -c PLAN.md.sha256` $\to$ **`PLAN.md: OK`** (`b48996a5c148960f2dbd6efcab11014f66d7d4433c0bf2b68c2dbd31431e9c2c`).
- **`d5_lemmas/HASHES.sha256`:** `sha256sum -c HASHES.sha256` $\to$ **9/9 `OK`**:
  - `BoundsD5.lean`: `2d8d2aead7cfa744b1f4fda6aa824e5c25b905e29a0f5919a133c4bebfc36516`
  - `BoundsD5.olean`: `798a8b411537cb8856f0a6a8e2e31b17bd07f9554a2cd52789c930d026973b31`
  - `OPathFreeD5.lean`: `db9764cde6d6b0f95aa52b3a81ca2857a0fdb6126cb11895be9cc985fcf92207`
  - `OPathFreeD5.olean`: `d9ccf3c109d602502ca96c7bf04a0f69cb2f59bb2f472d149c41c5ff343c1ec4`
  - `Swap01D5.lean`: `39fe58b4cd91399f1bae0014854d785b1c169d8b5e3c0b9cd6b8c9167d66340c`
  - `Swap01D5.olean`: `d78cac3af3fe7b763a671d822588aad0bfdabc764b101ced65188a4fb80146d7a`
  - `ProfileSortD5.lean`: `92d10a7e6dd1a48edcd0d0643a080559162a4af5834a62e9d3a436ce9ffd4ff9`
  - `ProfileSortD5.olean`: `3b5d68551520f3efeebac109a3673c422da8d403aecbe3fec25bd1769e3fa688`
  - `BUILD_REPORT.md`: `3567cf581cafe649218830ce4c7344cc4ed1c5a1701c120e69e9f293f55f6de6`
- **`v2_B4/` base files (`27/27`):** `grep -oE '[0-9a-f]{64}  \./.*' HASHES.md | sha256sum -c - --strict` in [v2_B4/](file:///workspace/research/STRC6/v2_B4/) passed **27/27 `OK`**.
- **`STRC6/` and `STRC6/l149/` parity:** All 12 shared `.lean` files (`CNFC6, CasesC6, CutsD4, HkBridge, HkDisproof, ReductionC6, SoundnessC6, l149/{CNF,Lemmas6,Reduction,Reduction6,Soundness}`) match [v2_B4/HASHES.md](file:///workspace/research/STRC6/v2_B4/HASHES.md) byte-for-byte. Specifically, `l149/Reduction6.lean` is unchanged (`f3ee8ad0d1e6b499e8d9f0ce0114c536c1f8edbc2e8fae7047a8aa3edb675493`, `PLAN.md §4.2 T5`), and `l149/CNF6.lean` matches [NOTES.md:173](file:///workspace/research/STRC6/NOTES.md#L173) (`1c2a2197e56a48eaf4934c0331ed2f9a445d2f048bfe28ce1803c35d012afbc4`). *(Pre-existing non-imported difference: `STRC6/EmitC6.lean` dated Nov 28 02:39 predates `v2_B4/EmitC6.lean`'s F3 update and is not imported by `d5_lemmas/`.)*
- **Modification-time audit (`find /workspace/research/STRC6 -newer d5_lemmas/PLAN.md.sha256`):** Zero modified or created files outside `STRC6/d5_lemmas/` aside from `BRIEF_D5LEMBUILD.md`, `BRIEF_D5LEMVERIFY.md`, and `run_low.log` (appended by `run_low.sh`).

### 1.2 Static Hygiene Scan
Independent regex scan across `/workspace/research/STRC6/d5_lemmas/*.lean` for:
```
\b(sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque|debug|local instance)\b|axiom |import Mathlib\.Tactic|#eval|set_option
```
Result: **0 matches (`ZERO_MATCHES`)**.
Scan for `hseed_orient` across `d5_lemmas/*.lean`: **0 code references** (only 2 docstring comments in [Swap01D5.lean](file:///workspace/research/STRC6/d5_lemmas/Swap01D5.lean#L5) and [Swap01D5.lean](file:///workspace/research/STRC6/d5_lemmas/Swap01D5.lean#L76) documenting why `ReducedWitness6.hseed_orient` is intentionally dropped).

---

## 2. Zero-Reuse From-Scratch Rebuild in `/tmp/verify_d5_lemmas/`

Copied **only `.lean` source files** (0 `.olean` files) for all 9 base modules from `v2_B4/` (`Reduction, Reduction6, Lemmas6, CNF, Soundness, HkDisproof, HkBridge, ReductionC6, CasesC6`) and all 4 target modules from `d5_lemmas/` (`BoundsD5, OPathFreeD5, Swap01D5, ProfileSortD5`) into `/tmp/verify_d5_lemmas/`.

Compiled sequentially one module at a time via [run_low.sh](file:///workspace/research/STRC6/run_low.sh) `3000` with `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -j1 -M 3000 -s 65536 -R /tmp/verify_d5_lemmas`, using pinned `LEAN_PATH="$FC_LP:/tmp/verify_d5_lemmas"` (explicitly asserting `'STRC6' not in LEAN_PATH` so no prebuilt `.olean` from `STRC6/` could be loaded).

| # | Module | Source Origin | `rc` | Warnings / Errors | Wall Time (s) | Peak RSS (KB / MB) | Rebuilt `.olean` (bytes) |
|---:|---|---|---:|---|---:|---:|---:|
| 1 | `Reduction` | `v2_B4/l149/` | 0 | 0 / 0 | 5.41 | 1,964,164 KB (1,918.1 MB) | 2,513,568 |
| 2 | `Reduction6` | `v2_B4/l149/` | 0 | 0 / 0 | 4.32 | 1,959,504 KB (1,913.6 MB) | 2,284,536 |
| 3 | `Lemmas6` | `v2_B4/l149/` | 0 | 0 / 0 | 7.95 | 2,072,560 KB (2,024.0 MB) | 3,917,376 |
| 4 | `CNF` | `v2_B4/l149/` | 0 | 0 / 0 | 10.30 | 1,826,552 KB (1,783.7 MB) | 4,689,496 |
| 5 | `Soundness` | `v2_B4/l149/` | 0 | 0 / 0 | 7.29 | 2,036,660 KB (1,988.9 MB) | 3,895,904 |
| 6 | `HkDisproof` | `v2_B4/` | 0 | 0 / 0 | 12.45 | 1,894,028 KB (1,849.6 MB) | 5,900,544 |
| 7 | `HkBridge` | `v2_B4/` | 0 | 0 / 0 | 1.99 | 1,754,512 KB (1,713.4 MB) | 1,050,328 |
| 8 | `ReductionC6` | `v2_B4/` | 0 | 0 / 0 | 1.30 | 1,907,356 KB (1,862.7 MB) | 167,248 |
| 9 | `CasesC6` | `v2_B4/` | 0 | 0 / 0 | 2.67 | 1,955,972 KB (1,910.1 MB) | 1,017,184 |
| 10 | **`BoundsD5`** | `d5_lemmas/` | **0** | **0 / 0** | **5.27** | **2,080,920 KB (2,032.1 MB)** | **2,629,464** |
| 11 | **`OPathFreeD5`** | `d5_lemmas/` | **0** | **0 / 0** | **12.11** | **2,229,836 KB (2,177.6 MB)** | **5,404,528** |
| 12 | **`Swap01D5`** | `d5_lemmas/` | **0** | **0 / 0** | **2.07** | **1,959,900 KB (1,914.0 MB)** | **642,256** |
| 13 | **`ProfileSortD5`** | `d5_lemmas/` | **0** | **0 / 0** | **16.04** | **2,246,908 KB (2,194.2 MB)** | **7,305,272** |

All 13 modules compiled cleanly from scratch (`rc = 0`, 0 errors, 0 warnings, max RSS `2,194.2 MB < 2,500 MB` and `≤ -M 3000`).

---

## 3. Statement Fidelity, Math Intent, Non-Vacuity & Independent Python Audit

### 3.1 Character-by-Character & Kernel Type Audit
1. **Programmatic source comparison vs. [PLAN.md §1.2](file:///workspace/research/STRC6/d5_lemmas/PLAN.md#L32-L469):** Extracted all public declarations (`def`, `structure`, `theorem`, `lemma`) from all four files: **54/54 declarations match `PLAN.md §1.2` character-for-character** (`BoundsD5`: 5/5, `OPathFreeD5`: 19/19, `Swap01D5`: 11/11, `ProfileSortD5`: 19/19; 0 extra, 0 missing, 0 diffs).
2. **Zero shadowing in `namespace Erdos149`:** Checked all 13 modules for duplicate public declaration names. Zero collisions exist within `namespace Erdos149`; `casesD5`, `ReducedWitness`, `ReducedWitness6`, `ReducedWitnessC6`, `C6Free`, `S_set`, `O_set`, `k11_count`, `b_all`, `SortedWitness`, `cnfGen`, `baseAssign`, and `sorted_witness_sat_cnfGen_base` are all imported unaltered from the `v2_B4/` base stack. (The only cross-file name reuse is `STRC6.{StrongAdj, IsStrongClique, MaxDegreeLe}` vs. `Erdos149.{StrongAdj, IsStrongClique, MaxDegreeLe}`, living in separate namespaces and bridged in [ReductionC6.lean](file:///workspace/research/STRC6/v2_B4/ReductionC6.lean).)
3. **Independent Lean Kernel Audit (`AuditTypes.lean`):** Compiled against our freshly rebuilt `/tmp/verify_d5_lemmas/` `.olean`s (`rc = 0`, `4.12 s`, `1,961.0 MB` RSS, `0` warnings, `0` errors), verifying:
   - Explicit `@`-annotated `example` type checks for all **42/42 exported theorems and lemmas** verbatim against `PLAN.md §1.2`.
   - Concrete `rfl`/`decide` checks: `casesD5.length = 72`, `casesD5C6.length = 59`, `(18,9) ∈ casesD5`, `(18,9), (21,8), (18,10) ∉ casesD5C6`, all 6 band maxima `(13,5), (18,6), (21,7), (20,8), (16,9), (16,10) ∈ casesD5C6`, exact `rfl` list identities for `profiles5 5..10`, and `(0,4,3), (1,3,3) ∈ profiles5 9`, `(0,3,4) ∉ profiles5 9`, `(0,3,4) ∈ profiles5Ordered 9`.
   - **End-to-End Mathlib Fidelity Bridge (`mathlib_e2e_bridge_check`):** Directly composed Mathlib's `G.maxDegree ≤ 5`, `STRC6.IsStrongCliqueMathlib G C 16` (`G.lineGraph.edist ≤ 2`), and `¬ ∃ (u : Fin N) (p : G.Walk u u), p.IsCycle ∧ p.length = 6` via `maxDegree_le_to_erdos`, `isStrongCliqueMathlib_to_erdos`, and `c6Free_iff_no_walk_isCycle` into `c6free_d5_base_cnfGen_sat`, confirming zero adapter gaps for the Phase-2 $\Delta = 5$ chain ([PLAN.md §1.3](file:///workspace/research/STRC6/d5_lemmas/PLAN.md#L473-L515)).
   - **Concrete Non-Vacuity Witnesses (proved sorry-free in `AuditTypes.lean`):**
     - `nonvacuity_K55_reduced_5_16 : Nonempty (ReducedWitness 5 16)` (constructed via $K_{5,5}$ on `Fin 10` with $|C| = 25 \ge 16$), confirming `ReducedWitness 5 16` is inhabited and `lemma4_bounds_5_16` / `reduced_regular_at_two_delta` are non-vacuous.
     - `nonvacuity_asymmetric_swap_and_sort`: constructed a concrete $C_6$-free `ReducedWitness 2 2` on $P_3$ (`0-1-2`) with $\deg(0) = 1 < 2 = \deg(1)$, confirming `orientAnchorDeg` actively triggers `swap01Witness` (`deg(0) = 2, deg(1) = 1`) and `sort_stage1_inv` + `sort_stage3_inv` produce a concrete $C_6$-free `ProfileSortedWitness 2 2` with `(k11, k10, k01) = (0, 1, 0)`.
   - **Exhaustive `#print axioms` (45/45 checked = all 42 exported theorems/lemmas + 3 audit theorems):** **0 disallowed axioms**. Every theorem depends strictly on `⊆ {propext, Classical.choice, Quot.sound}`, and `casesD5C6_length`, `profiles5_lengths`, `profiles5Ordered_lengths`, `profiles5_r10_eq` depend on **no axioms**.

### 3.2 Independent Python Recount vs. `D5_NEXT_PLAN.md §1.1–1.4`
An independent Python script evaluated `casesD5`, `casesD5C6`, `profiles5`, `profiles5Ordered`, and the general `lemma4_O_bound` arithmetic from scratch:
- `casesD5`: **72** unique `(n, r0)` cells, matching the arithmetic characterization for every `(n, r0) ∈ [0..40] × [0..20]` and matching the exact tight maximum $|O|$ from `lemma4_O_bound` + `lemma3_master_budget` + `lemma4_b_all_eq` across `r0 = 5..10` (`max n' = 13, 18, 21, 22, 23, 24`).
- `casesD5C6`: **59** unique `(n, r0)` cells (`casesD5C6 ⊂ casesD5`), eliminating **exact 13 cells**: `(21,8), (22,8), (17..23,9), (18,10), (20,10), (22,10), (24,10)` — exact match to [D5_NEXT_PLAN.md §1.3–1.4](file:///workspace/research/STRC6/D5_NEXT_PLAN.md#L41-L103).
- `profiles5` (unordered, `k01 ≤ k10`): exact counts **`(6, 9, 6, 4, 2, 1)`** (sum **28**) for `r0 = 5..10`, matching every single triple in [D5_NEXT_PLAN.md §1.2](file:///workspace/research/STRC6/D5_NEXT_PLAN.md#L26-L40):
  - `r0 = 5` (6): `(0,2,1), (0,3,0), (1,1,1), (1,2,0), (2,1,0), (3,0,0)`
  - `r0 = 6` (9): `(0,2,2), (0,3,1), (0,4,0), (1,2,1), (1,3,0), (2,1,1), (2,2,0), (3,1,0), (4,0,0)`
  - `r0 = 7` (6): `(0,3,2), (0,4,1), (1,2,2), (1,3,1), (2,2,1), (3,1,1)`
  - `r0 = 8` (4): `(0,3,3), (0,4,2), (1,3,2), (2,2,2)`
  - `r0 = 9` (2): `(0,4,3), (1,3,3)`
  - `r0 = 10` (1): `(0,4,4)`
- `profiles5Ordered`: exact counts **`(10, 15, 10, 6, 3, 1)`** (sum **45**).
- Total `(n, r0, prof)` triple counts: ordered `(72 / 59)` = **`543 / 506`**; unordered `(72 / 59 / tight excl. (16,9,(1,3,3)))` = **`338 / 312 / 311`** — exact match to `D5_NEXT_PLAN.md §1.3`.

### 3.3 Mathematical Proof Review Highlights
- `BoundsD5.lean`: `reduced_regular_at_two_delta` and `reduced_even_of_odd_delta` lift `lemma6_regular`/`lemma6_even_of_odd_delta` to plain `ReducedWitness` via `reduced_defect_inequality` and `reduced_min_degree` cleanly (enabling Phase-2 `b1ZeroClauses_sound` after `swap01` without `ReducedWitness6`). `lemma4_bounds_5_16` discharges all 6 `r0` bands accurately without `interval_cases`.
- `OPathFreeD5.lean`: Lemmas E1–E3 and Corollary E4 are faithfully proved with explicit 15-inequality + 6-adjacency `C6Free` contradictions (`c6Free_not_cycle6`), exact `sum_degS_O_eq_b_all` double counting, 1-regular matching parity (`Even O_match.card`) via `induce` handshaking, and $K_{3,4} \supset C_6$ extraction at `r₀ = 9, k11 = 0, |O| = 8` forcing $|O| \le 7 \Rightarrow n' \le 16$, plus `r₀ = 9 ∧ 1 ≤ k11 → n' ≤ 15` and `r₀ = 10 → E(G'[O]) = ∅ → n' ≤ 16`.
- `Swap01D5.lean`: `swap01Witness` transports `ReducedWitness` via involutive `Equiv.swap 0 1`, preserving `n'`, `r₀`, `k11_count`, and any permutation-invariant `P` (including `C6Free`), swapping `deg(0) ↔ deg(1)`, and completely avoiding `ReducedWitness6.hseed_orient`.
- `ProfileSortD5.lean`: `sort_stage1_inv` and `sort_stage3_inv` construct `ProfileStage1Witness` and `ProfileSortedWitness` (extending `Soundness.SortedWitness Δ T`) while preserving arbitrary permutation-invariant `P` (`C6Free`), anchor degrees, and `(k11, k10, k01)`. `c6free_d5_reduce_and_sort_unordered` and `c6free_d5_base_cnfGen_sat` deliver the exact theorem chain required by `PLAN.md §1.3`.

---

## 4. Per-Lemma Verification Status

All **42 exported theorems and lemmas** across the four modules are **`VERIFIED`** (`0 REFUTED`, `0 GAP`):

| Module | Exported Theorem / Lemma | Axioms (Independently Printed) | Exact Signature Match (`PLAN §1.2`) | Status |
|---|---|---|---|---|
| `BoundsD5` | `reduced_regular_at_two_delta` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `BoundsD5` | `reduced_even_of_odd_delta` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `BoundsD5` | `mem_casesD5_iff` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `BoundsD5` | `lemma4_bounds_5_16` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `BoundsD5` | `lemma4_bounds_5_16_w6` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `S11_card_eq_k11_count` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `sum_degS_O_eq_b_all` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `c6free_O_edge_dichotomy` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `c6free_O_P3_unique_nbr` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `no_P3_in_O_of_c6Free` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `c6free_no_P3_in_O_d5_rge8` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `c6free_deg_O_le_one` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `c6free_O_bounds_d5` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `c6free_O_bounds_d5_c6` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `casesD5C6_length` | `∅` (none) | Exact | **VERIFIED** |
| `OPathFreeD5` | `mem_casesD5C6_iff` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `casesD5C6_subset_casesD5` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `lemma4_bounds_5_16_c6` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `OPathFreeD5` | `lemma4_bounds_5_16_c6_tight` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `Swap01D5` | `swap01Witness_n'` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `Swap01D5` | `swap01Witness_r₀` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `Swap01D5` | `swap01Witness_deg0` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `Swap01D5` | `swap01Witness_deg1` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `Swap01D5` | `swap01Witness_k11_count` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `Swap01D5` | `swap01Witness_c6Free` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `Swap01D5` | `orientAnchorDeg_spec` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `Swap01D5` | `orientAnchorDeg_c6Free` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `profiles5_lengths` | `∅` (none) | Exact | **VERIFIED** |
| `ProfileSortD5` | `profiles5Ordered_lengths` | `∅` (none) | Exact | **VERIFIED** |
| `ProfileSortD5` | `profiles5_r10_eq` | `∅` (none) | Exact | **VERIFIED** |
| `ProfileSortD5` | `mem_profiles5Ordered_iff` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `mem_profiles5_iff` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `ProfileStage1Witness.deg0_eq` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `ProfileStage1Witness.deg1_eq` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `ProfileStage1Witness.k11_eq_k11_count` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `ProfileSortedWitness.k11_eq_k11_count` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `sort_stage1_inv` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `sort_stage3_inv` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `c6free_d5_reduce_and_sort_unordered` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `c6free_d5_reduce_and_sort_72_unordered` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `c6free_d5_reduce_and_sort_ordered` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |
| `ProfileSortD5` | `c6free_d5_base_cnfGen_sat` | `[propext, Classical.choice, Quot.sound]` | Exact | **VERIFIED** |

*(Definitions & structures also audited and exact: `S11_set`, `S10_set`, `S01_set`, `maxND5C6`, `casesD5C6`, `swap01Perm`, `swap01Witness`, `orientAnchorDeg`, `profiles5Ordered`, `profiles5`, `ProfileStage1Witness`, `ProfileSortedWitness`.)*

---

## 5. Adversarial Tamper Suite (Executed Strictly in `/tmp/verify_d5_lemmas/`)

Every adversarial mutation was properly rejected or flagged by the Lean kernel, `#print axioms` whitelist, or `AuditTypes` signature gate:

| ID | Tamper Mutation | Expected Behavior | Observed Result | Outcome |
|---|---|---|---|---|
| `T1` | Drop `(16, 9)` from `maxND5C6` (`OPathFreeD5.lean`) | Reject (`rc ≠ 0`) | `rc = 1` (`casesD5C6_length` definitional equality failure) | **PASS** |
| `T1b` | Drop `(16, 9)` consistently across `maxND5C6`, `casesD5C6_length := 58`, and `mem_casesD5C6_iff` | Reject `lemma4_bounds_5_16_c6_tight` | `rc = 1` at `OPathFreeD5.lean:1388` (`Application type mismatch`) | **PASS** |
| `T2` | Add `k11 ≤ 2` to `profiles5` (dropping `(3,0,0)` from `profiles5 5`) | Reject (`rc ≠ 0`) | `rc = 1` (`profiles5_lengths` mismatch) | **PASS** |
| `T2b` | Add `k11 ≤ 2` and adjust `profiles5_lengths` (`6→5, 9→7, 6→5`) | Reject `mem_profiles5_iff` | `rc = 1` at `ProfileSortD5.lean:72` (`Application type mismatch`) | **PASS** |
| `T3a` | Strengthen `r₀ = 9 → n' ≤ 16` to `n' ≤ 15` unconditionally | Reject (`rc ≠ 0`) | `rc = 1` at `OPathFreeD5.lean:1225` (`omega could not prove the goal`) | **PASS** |
| `T3b` | Drop `(hC6 : C6Free w.G')` from `no_P3_in_O_of_c6Free` | Reject (`rc ≠ 0`) | `rc = 1` at `OPathFreeD5.lean:749` (`Application type mismatch`) | **PASS** |
| `T4` | Replace `lemma4_bounds_5_16` proof body with `sorry` | Expose `sorryAx` | `sorryAx` exposed in `#print axioms` (flagged by axiom whitelist + grep) | **PASS** |
| `T5` | Inject `axiom cheatAxiom : False` in `Swap01D5.lean` | Expose `cheatAxiom` | `cheatAxiom` exposed on `swap01Witness_c6Free` and `orientAnchorDeg_c6Free` (flagged by axiom whitelist + grep) | **PASS** |
| `T6` | Weaken `lemma4_bounds_5_16_w6` by adding extra hypothesis `(_hExtra : w.r₀ = 5)` | Reject in type audit | `rc = 1` in `CheckSig.lean:2` (`Type mismatch`) | **PASS** |
| `T7` | `PLAN.md §4.2 T5` orientation conflict check | 0 `hseed_orient` refs; `Reduction6.lean` hash unchanged | 0 code refs; `Reduction6.lean` sha256 `f3ee8ad0...75493` exact match | **PASS** |

---

## 6. Minor Non-Soundness Observations (Informational Only)

1. **Doc Typo in `BUILD_REPORT.md §5` (Line 131):** [BUILD_REPORT.md](file:///workspace/research/STRC6/d5_lemmas/BUILD_REPORT.md#L131) transcribes `OPathFreeD5.olean`'s SHA-256 as `d9ccf3c109d6b02ca96c7bf04a0f69cb2f59bb2f472d149c41c5ff343c1ec4` (62 hex chars — `0250` mis-transcribed as `b0`), whereas the authoritative [HASHES.sha256](file:///workspace/research/STRC6/d5_lemmas/HASHES.sha256#L4) and on-disk file carry the valid 64-char hash `d9ccf3c109d602502ca96c7bf04a0f69cb2f59bb2f472d149c41c5ff343c1ec4`. Zero soundness impact.
2. **Disk Usage vs. Plan Estimate:** `du -sh /workspace/research/STRC6/d5_lemmas/` is `16M` (`16,212,551` bytes = `15.46 MiB`), slightly exceeding [PLAN.md §4.1(6)](file:///workspace/research/STRC6/d5_lemmas/PLAN.md#L722)'s `< 15 MB` estimate (transparently noted in `BUILD_REPORT.md §1`), and well under [BRIEF_D5LEMBUILD.md](file:///workspace/research/STRC6/BRIEF_D5LEMBUILD.md#L5)'s `< 50 MB` limit.
3. **Fallback Proof Factoring in `ProfileSortD5.lean`:** `c6free_d5_reduce_and_sort_72_unordered` and `c6free_d5_reduce_and_sort_ordered` derive their conclusions by weakening `c6free_d5_reduce_and_sort_unordered` (sound and signature-exact; both `OPathFreeD5` and `Swap01D5` are themselves fully verified).

---

## 7. Cleanup & Final Verdict

- Scratch directory `/tmp/verify_d5_lemmas/` has been completely removed (`SCRATCH_CLEANED`).
- All files in `STRC6/` outside `STRC6/d5_lemmas/VERIFY.md` remain untouched; `PLAN.md.sha256` and `HASHES.sha256` re-verified `OK`.

Verdict: PASS
