# D5 Batch Execution Report (`Δ = 5, T = 16`, `C6`-Free Strong Cliques)

- **Status:** **READY FOR AUDIT** *(no global bound claim made prior to fresh independent Neon end-to-end audit and Lean-to-CNF bridge review)*
- **Date:** 2026-11-28
- **Authoritative Batch Directory:** `/workspace/research/STRC6/d5_batch/` (`16 MB` total, budget `< 50 MB`)
- **Off-Workspace Scratch & Artifacts:** `/tmp/D5BATCH/` (`32.94 MB` Lean CNFs in `/tmp/D5BATCH/cnf_lean/`, `32.175 MB` compressed LRAT proofs in `/tmp/D5BATCH/lrat_xz/`, `634`-line log in `/tmp/D5BATCH/results.jsonl`)

---

## 1. Scope & Reduction Summary

This batch covers all **59 open `(n, r0)` cells** of `casesD5C6` (`d5_lemmas/OPathFreeD5.lean`, `c6free_d5_reduce_and_sort_unordered` from `d5_lemmas/ProfileSortD5.lean`) under the `(a1)` `swap01` orientation (`k10 ≥ k01`, `profiles5`) and tight `(16, 9, (1,3,3))` exclusion (`sw.r₀ = 9 → 1 ≤ sw.k11 → sw.n' ≤ 15`), decomposed into **180 leaves**:

| `r0` | `n` Range | Cells | Mode | Leaves | Raw CEGAR Cuts | `drat-trim` Core Cuts | Max Vars | Max Clauses | Total LRAT (MB) | Total `.lrat.xz` (MB) | Max `cake` RSS (MB) | Max `reenc` `cake` RSS (MB) |
| ---: | :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `5` | `7..13` | 7 | `unsplit(t2a=true)` | 7 | 136 | 28 | 1,677 | 5,990 | 0.207 | 0.112 | 25.07 | 20.98 |
| `6` | `7..18` | 12 | `unsplit(t2a=true)` | 12 | 1,941 | 1,156 | 3,233 | 26,109 | 2.968 | 1.406 | 75.92 | 69.98 |
| `7` | `7..18` | 12 | `light(t2a=true)` | 72 | 2,391 | 840 | 5,281 | 24,511 | 14.209 | 5.607 | 90.00 | 84.97 |
| `7` | `19..21` | 3 | `light(t2a=false)` | 18 | 0 | 0 | 4,767 | 17,716 | 2.151 | 0.716 | 52.94 | 39.98 |
| `8` | `8..20` | 13 | `light(t2a=true)` | 52 | 900 | 496 | 5,395 | 34,504 | 39.029 | 16.006 | 295.85 | 314.84 |
| `9` | `9..16` | 8 | `light(t2a=true)` *(only `(0,4,3)` at `n=16`)* | 15 | 250 | 103 | 3,960 | 14,463 | 19.397 | 8.001 | 935.90 | 800.98 |
| `10` | `10,12,14,16` | 4 | `r10Light(t2a=true)` | 4 | 0 | 0 | 4,307 | 17,914 | 0.925 | 0.327 | 80.83 | 122.98 |
| **Total** | — | **59** | — | **180** | **5,618** | **2,623** | **5,395** | **34,504** | **78.885** | **32.175** | **935.90** | **800.98** |

*(Note on `(r0=7)` total row: `14.209 + 2.151 = 16.360 MB` LRAT and `5.607 + 0.716 = 6.323 MB` `.lrat.xz` across all 15 `r0=7` cells / 90 leaves.)*

---

## 2. Lean Formalization & Axiom Audit

All formal modules were compiled sequentially via `/workspace/research/STRC6/run_low_d5.sh 3000` (`lean -j1 -M 3000 -s 65536 -R`), with zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, and zero custom axioms (`#print axioms` strictly `⊆ {propext, Classical.choice, Quot.sound}`):

1. [CNFC6_D5.lean](file:///workspace/research/STRC6/d5_batch/CNFC6_D5.lean) (`CNFC6_D5.olean`): defines critique-approved `LeafMode` (`unsplit`, `light`, `r10Light`), `LeafD5`, `profileUnitClausesD5`, `b1ZeroClausesD5`, `unsplitAnchorC6Tuples`, `profAnchorC6Tuples`, `cnfD5Gen`, `cnfD5`, `cnfD5NumVars`, and proves `cnfD5_valid`.
2. [BridgeD5.lean](file:///workspace/research/STRC6/d5_batch/BridgeD5.lean) (`BridgeD5.olean`): proves `LeafCompat` and `cnfD5_sat_of_sorted` (`ProfileSortedWitness 5 16 → C6Free sw.G' → LeafCompat sw p → ∃ σ, evalCNF σ (cnfD5 p) = true`).
3. [CutsD5_r5.lean](file:///workspace/research/STRC6/d5_batch/CutsD5_r5.lean) .. [CutsD5_r10.lean](file:///workspace/research/STRC6/d5_batch/CutsD5_r10.lean): auto-generated `drat-trim` minimal residual `C6Tuple` cut lists (`2,623` cuts across 180 leaves).
4. [LeavesD5.lean](file:///workspace/research/STRC6/d5_batch/LeavesD5.lean) (`LeavesD5.olean`): defines `leavesD5List` (`leavesD5List_length : length = 180`), proves `leavesD5List_valid_params`, and proves `leavesD5List_covered` against `casesD5C6`, `profiles5`, and `(sw.r₀ = 9 → 1 ≤ sw.k11 → sw.n' ≤ 15)`.
5. [EmitC6_D5.lean](file:///workspace/research/STRC6/d5_batch/EmitC6_D5.lean) & [EmitC6_P0.lean](file:///workspace/research/STRC6/d5_batch/EmitC6_P0.lean): streaming `IO.FS.Handle.putStrLn` DIMACS CNF emitters (`EmitC6_D5` peak RSS `1904.11 MB`, total emit wall `14.00 s` across `r5..r10`).
6. [HairyK5.lean](file:///workspace/research/STRC6/d5_batch/HairyK5.lean) (`HairyK5.olean`): formalizes the 10-vertex hairy `K_5` sharpness witness (`hairyK5Edges_card = 15`, `hairyK5_maxDegree ≤ 5`, `hairyK5_strongClique`, `hairyK5_c6Free`).
7. [SoundnessC6_D5.lean](file:///workspace/research/STRC6/d5_batch/SoundnessC6_D5.lean) (`SoundnessC6_D5.olean`, `1.54 s`, `1921.42 MB` RSS): proves and verifies axioms (`[propext, Classical.choice, Quot.sound]`) on:
   - `Erdos149.cnfD5List_valid`
   - `Erdos149.c6free_5_16_implies_cases_sat`
   - `Erdos149.c6free_strong_clique_bound_deg5_conditional`
   - `Erdos149.c6free_strong_clique_bound_deg5_mathlib`
   - `Erdos149.hairyK5_sharpness`

---

## 3. Byte-Identity Parity, Primary Certification, and Independent Re-Encode

- **Phase 0 (`run_p0.py`, `24.03 s` + `reenc_leaf` checks):**
  - 5/5 tiny & control CNFs 100% SHA-256 byte-identical between Lean and [d5_serializer.py](file:///workspace/research/STRC6/d5_batch/d5_serializer.py); `tiny_u_7_5`, `tiny_l_7_7_041`, `tiny_r10_10_10` certified `s VERIFIED UNSAT` by `cake_lpr_safe`; `ctrl_D5T15_10_6` & `ctrl_D5T12_10_7_032` confirmed Lean CNF SAT (`rc = 10`) + CEGAR `SAT_VERIFIED_C6FREE`.
  - `P0.1` (`r0 = 6`): `t2a = True` beat `t2a = False` on `drat-trim` core cuts (`(10,6): 174 vs 209`, `(12,6): 318 vs 477`, `(14,6): 64 vs 291`, `(15,6): 0 vs 66`, `(18,6): 0 vs 0`).
  - `P0.2` (`r0 = 7`): `(21,7)(3,1,1)` with `t2a = False` reduced clauses `43,924 -> 17,716`, LRAT `0.82 -> 0.13 MB`, `cake` RSS `163.96 -> 49.98 MB` (`core = 0`), subsequently verified across all 18 leaves of `(19..21, 7)` (`core = 0`, `cegar_s ≤ 0.0303 s`).
  - `P0.4`: 44k-clause Lean streaming emit (`(21,7)(3,1,1)`, `t2a = True`, `43,924` clauses) took `1.5021 s`, RSS `1900.04 MB`, byte-identical (`96e4b696f2fd0bed...`). Probing `r10Light` at `T ∈ [1..15]` for `n = 10..32` yielded `UNSAT` at `iters = 1` (`raw = 0`) because `deg = 5` (`minDeg ≥ 10 - 5`) + `b1Zero` + anchor cuts already make `n ≤ 32` infeasible.
- **Phase 1 Parity ([run_p1.py](file:///workspace/research/STRC6/d5_batch/run_p1.py)):** **180 / 180** Lean-emitted CNFs in `/tmp/D5BATCH/cnf_lean/` (`32.94 MB` total) passed `audit_dimacs_file` and matched Python `d5_serializer.py` with **100% SHA-256 byte-identity**. Manifest: [lean_cnf_sha256.txt](file:///workspace/research/STRC6/d5_batch/manifests/lean_cnf_sha256.txt).
- **Phase 2 Primary Certification ([run_p2.py](file:///workspace/research/STRC6/d5_batch/run_p2.py)):** **180 / 180** authoritative Lean CNFs solved by `cadical -q --lrat=true --binary=true` (**no `-t`**) and certified by `/workspace/tools/cake_lpr/cake_lpr_safe` (`rc == 0` and stdout ending `"s VERIFIED UNSAT"`), wall `40.51 s`, peak `lrat_wall_s = 2.6124 s`, peak `cake_wall_s = 1.2151 s`, peak `cake_rss_mb = 935.90 MB` (`n16_r9_p0_4_3_t2a`). Manifests: [lean_cert_manifest.json](file:///workspace/research/STRC6/d5_batch/manifests/lean_cert_manifest.json) and [lean_lrat_xz_sha256.txt](file:///workspace/research/STRC6/d5_batch/manifests/lean_lrat_xz_sha256.txt).
- **Phase 3 Independent Re-Encode Option A ([run_p3.py](file:///workspace/research/STRC6/d5_batch/run_p3.py)):** Separate Totalizer + suffix-SB2 encoder ([reenc/encoder_d5.py](file:///workspace/research/STRC6/d5_batch/reenc/encoder_d5.py)) + brute-force witness/CNF auditor ([reenc/checker.py](file:///workspace/research/STRC6/d5_batch/reenc/checker.py)) + CaDiCaL binary LRAT + `cake_lpr_safe`, run cleanly under `/workspace/research/STRC6/run_low_d5.sh 2500`:
  - **180 / 180 leaves covering 59 / 59 cells** independently confirmed **`s VERIFIED UNSAT`** (`wall_s = 69.08 s`, peak `cake_rss_mb = 800.98 MB` on `n16_r9_p0_4_3_t2a`, zero disagreements).
  - **3 `k10 < k01` mirror spot-checks** (`mirror_12_7_023`, `mirror_14_8_024`, `mirror_14_9_034`): all `VERIFIED_UNSAT` (`cake` RSS `27.04`, `44.00`, `34.97 MB`).
  - **4 independent SAT non-vacuity controls** (`re_ctrl_10_6_T15` recovering Hairy `K_5` with `clique_size = 15`; `re_ctrl_12_6_T14` with `clique_size = 14`; `re_ctrl_10_7_032_T12` with `clique_size = 12`; `re_ctrl_10_7_131_T10` with `clique_size = 10`): all `SAT_VERIFIED` by brute-force `verify_witness`.
  - Manifest: [reenc_manifest.json](file:///workspace/research/STRC6/d5_batch/manifests/reenc_manifest.json).

---

## 4. Per-Cell Results Table (59 Open Cells)

| Cell `(n, r0)` | Leaves | Mode | Core Cuts | Max Clauses | LRAT Sum (MB) | `.lrat.xz` Sum (MB) | Peak `cake` RSS (MB) | Peak `reenc` `cake` RSS (MB) | Status |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `(7, 5)` | 1 | `unsplit` | 0 | 920 | 0.005 | 0.003 | 19.43 | 19.54 | `VERIFIED UNSAT` |
| `(8, 5)` | 1 | `unsplit` | 7 | 1,272 | 0.010 | 0.005 | 19.56 | 19.66 | `VERIFIED UNSAT` |
| `(9, 5)` | 1 | `unsplit` | 8 | 1,906 | 0.016 | 0.009 | 19.56 | 19.66 | `VERIFIED UNSAT` |
| `(10, 5)` | 1 | `unsplit` | 13 | 2,601 | 0.027 | 0.014 | 19.56 | 19.66 | `VERIFIED UNSAT` |
| `(11, 5)` | 1 | `unsplit` | 0 | 3,476 | 0.052 | 0.029 | 19.56 | 19.66 | `VERIFIED UNSAT` |
| `(12, 5)` | 1 | `unsplit` | 0 | 4,598 | 0.054 | 0.029 | 19.99 | 19.66 | `VERIFIED UNSAT` |
| `(13, 5)` | 1 | `unsplit` | 0 | 5,990 | 0.044 | 0.023 | 25.07 | 20.98 | `VERIFIED UNSAT` |
| `(7, 6)` | 1 | `unsplit` | 0 | 1,038 | 0.007 | 0.004 | 19.56 | 19.66 | `VERIFIED UNSAT` |
| `(8, 6)` | 1 | `unsplit` | 23 | 1,472 | 0.023 | 0.013 | 19.56 | 19.66 | `VERIFIED UNSAT` |
| `(9, 6)` | 1 | `unsplit` | 101 | 2,225 | 0.095 | 0.053 | 20.98 | 19.66 | `VERIFIED UNSAT` |
| `(10, 6)` | 1 | `unsplit` | 174 | 3,123 | 0.277 | 0.146 | 33.98 | 30.95 | `VERIFIED UNSAT` |
| `(11, 6)` | 1 | `unsplit` | 311 | 4,377 | 0.424 | 0.217 | 46.01 | 48.99 | `VERIFIED UNSAT` |
| `(12, 6)` | 1 | `unsplit` | 318 | 5,865 | 0.389 | 0.200 | 45.95 | 58.99 | `VERIFIED UNSAT` |
| `(13, 6)` | 1 | `unsplit` | 165 | 7,629 | 0.647 | 0.310 | 65.98 | 52.99 | `VERIFIED UNSAT` |
| `(14, 6)` | 1 | `unsplit` | 64 | 9,953 | 0.402 | 0.182 | 53.97 | 49.84 | `VERIFIED UNSAT` |
| `(15, 6)` | 1 | `unsplit` | 0 | 12,894 | 0.223 | 0.100 | 51.00 | 45.98 | `VERIFIED UNSAT` |
| `(16, 6)` | 1 | `unsplit` | 0 | 16,551 | 0.198 | 0.081 | 58.84 | 54.97 | `VERIFIED UNSAT` |
| `(17, 6)` | 1 | `unsplit` | 0 | 20,932 | 0.140 | 0.053 | 63.98 | 60.95 | `VERIFIED UNSAT` |
| `(18, 6)` | 1 | `unsplit` | 0 | 26,109 | 0.142 | 0.047 | 75.92 | 69.98 | `VERIFIED UNSAT` |
| `(7, 7)` | 6 | `light` | 0 | 1,391 | 0.040 | 0.022 | 20.19 | 20.16 | `VERIFIED UNSAT` |
| `(8, 7)` | 6 | `light` | 0 | 1,886 | 0.067 | 0.036 | 20.19 | 20.16 | `VERIFIED UNSAT` |
| `(9, 7)` | 6 | `light` | 86 | 2,571 | 0.151 | 0.084 | 20.19 | 20.16 | `VERIFIED UNSAT` |
| `(10, 7)` | 6 | `light` | 130 | 3,372 | 0.351 | 0.195 | 22.94 | 20.29 | `VERIFIED UNSAT` |
| `(11, 7)` | 6 | `light` | 200 | 4,434 | 0.601 | 0.325 | 29.89 | 42.90 | `VERIFIED UNSAT` |
| `(12, 7)` | 6 | `light` | 226 | 5,785 | 1.123 | 0.581 | 52.05 | 53.97 | `VERIFIED UNSAT` |
| `(13, 7)` | 6 | `light` | 112 | 7,516 | 1.842 | 0.872 | 72.98 | 66.84 | `VERIFIED UNSAT` |
| `(14, 7)` | 6 | `light` | 63 | 9,715 | 2.395 | 1.047 | 73.91 | 82.93 | `VERIFIED UNSAT` |
| `(15, 7)` | 6 | `light` | 23 | 12,442 | 2.059 | 0.824 | 62.97 | 66.04 | `VERIFIED UNSAT` |
| `(16, 7)` | 6 | `light` | 0 | 15,769 | 1.756 | 0.617 | 59.95 | 54.98 | `VERIFIED UNSAT` |
| `(17, 7)` | 6 | `light` | 0 | 19,768 | 1.872 | 0.543 | 71.92 | 67.06 | `VERIFIED UNSAT` |
| `(18, 7)` | 6 | `light` | 0 | 24,511 | 1.951 | 0.462 | 90.00 | 84.97 | `VERIFIED UNSAT` |
| `(19, 7)` | 6 | `light(not2a)` | 0 | 14,230 | 0.767 | 0.279 | 41.91 | 32.90 | `VERIFIED UNSAT` |
| `(20, 7)` | 6 | `light(not2a)` | 0 | 15,925 | 0.690 | 0.225 | 46.00 | 35.85 | `VERIFIED UNSAT` |
| `(21, 7)` | 6 | `light(not2a)` | 0 | 17,716 | 0.694 | 0.212 | 52.94 | 39.98 | `VERIFIED UNSAT` |
| `(8, 8)` | 4 | `light` | 0 | 2,312 | 0.059 | 0.029 | 20.81 | 20.73 | `VERIFIED UNSAT` |
| `(9, 8)` | 4 | `light` | 0 | 3,022 | 0.073 | 0.034 | 20.81 | 20.73 | `VERIFIED UNSAT` |
| `(10, 8)` | 4 | `light` | 0 | 3,864 | 0.142 | 0.074 | 20.94 | 20.73 | `VERIFIED UNSAT` |
| `(11, 8)` | 4 | `light` | 103 | 4,914 | 0.257 | 0.138 | 22.96 | 20.73 | `VERIFIED UNSAT` |
| `(12, 8)` | 4 | `light` | 131 | 6,202 | 0.662 | 0.344 | 35.94 | 29.84 | `VERIFIED UNSAT` |
| `(13, 8)` | 4 | `light` | 175 | 7,820 | 1.661 | 0.804 | 69.92 | 65.05 | `VERIFIED UNSAT` |
| `(14, 8)` | 4 | `light` | 87 | 9,832 | 7.638 | 3.314 | 295.85 | 271.90 | `VERIFIED UNSAT` |
| `(15, 8)` | 4 | `light` | 0 | 12,334 | 10.163 | 4.454 | 251.91 | 314.84 | `VERIFIED UNSAT` |
| `(16, 8)` | 4 | `light` | 0 | 15,384 | 5.651 | 2.416 | 154.84 | 153.96 | `VERIFIED UNSAT` |
| `(17, 8)` | 4 | `light` | 0 | 19,054 | 3.899 | 1.554 | 119.91 | 110.05 | `VERIFIED UNSAT` |
| `(18, 8)` | 4 | `light` | 0 | 23,416 | 3.202 | 1.173 | 111.98 | 105.00 | `VERIFIED UNSAT` |
| `(19, 8)` | 4 | `light` | 0 | 28,542 | 2.859 | 0.924 | 113.95 | 103.92 | `VERIFIED UNSAT` |
| `(20, 8)` | 4 | `light` | 0 | 34,504 | 2.764 | 0.749 | 134.95 | 123.91 | `VERIFIED UNSAT` |
| `(9, 9)` | 2 | `light` | 0 | 3,676 | 0.050 | 0.020 | 21.54 | 21.73 | `VERIFIED UNSAT` |
| `(10, 9)` | 2 | `light` | 0 | 4,599 | 0.063 | 0.025 | 21.54 | 21.73 | `VERIFIED UNSAT` |
| `(11, 9)` | 2 | `light` | 0 | 5,679 | 0.084 | 0.035 | 22.95 | 21.73 | `VERIFIED UNSAT` |
| `(12, 9)` | 2 | `light` | 0 | 6,969 | 0.123 | 0.051 | 24.98 | 21.92 | `VERIFIED UNSAT` |
| `(13, 9)` | 2 | `light` | 0 | 8,541 | 0.740 | 0.319 | 61.93 | 54.83 | `VERIFIED UNSAT` |
| `(14, 9)` | 2 | `light` | 57 | 10,498 | 0.360 | 0.149 | 39.90 | 37.06 | `VERIFIED UNSAT` |
| `(15, 9)` | 2 | `light` | 46 | 12,833 | 2.455 | 1.037 | 105.85 | 99.98 | `VERIFIED UNSAT` |
| `(16, 9)` | 1 | `light` | 0 | 14,463 | 15.522 | 6.365 | 935.90 | 800.98 | `VERIFIED UNSAT` |
| `(10, 10)` | 1 | `r10Light` | 0 | 5,954 | 0.051 | 0.019 | 25.04 | 21.73 | `VERIFIED UNSAT` |
| `(12, 10)` | 1 | `r10Light` | 0 | 8,734 | 0.076 | 0.025 | 27.96 | 25.85 | `VERIFIED UNSAT` |
| `(14, 10)` | 1 | `r10Light` | 0 | 12,536 | 0.164 | 0.060 | 41.98 | 38.98 | `VERIFIED UNSAT` |
| `(16, 10)` | 1 | `r10Light` | 0 | 17,914 | 0.633 | 0.224 | 80.83 | 122.98 | `VERIFIED UNSAT` |

---

## 5. Integrity & Disk Budget Verification

- Read-only baseline [INPUT_HASHES.sha256](file:///workspace/research/STRC6/d5_batch/INPUT_HASHES.sha256): **33 / 33 OK** (`v2_B4/`, `l149/`, `d5_lemmas/`, `d5_reenc/` completely untouched).
- `/workspace/research/STRC6/d5_batch/` footprint: **16 MB** (`< 50 MB` limit), zero `.cnf` / `.lrat*` / `.drat` / `.core` files on `/workspace`.
- Full deliverable checksum manifest: [d5_batch_artifacts.sha256](file:///workspace/research/STRC6/d5_batch/manifests/d5_batch_artifacts.sha256).
