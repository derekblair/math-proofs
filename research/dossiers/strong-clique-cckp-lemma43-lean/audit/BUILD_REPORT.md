# Build Report (`STRC6/cckp43/` — Hydrogen Build)

> **Epistemic Status:** **Candidate (`READY FOR VERIFY`)** — All 7 Lean 4 modules compiled cleanly (`rc = 0`, `0` errors, `0` warnings) under Lean `v4.33.1`. **Independent verification by a fresh Neon session is pending** (zero-reuse rebuild, `AuditTypes.lean`, and T1–T6 adversarial tamper suite have not yet run). Scope is strictly the corrected CCKP Lemma 4.3 for all `k ≥ 3`; no Direction D completion claim is made.

---

## 1. Sequential Build Summary

- `Defs.lean` and `Special.lean` were compiled sequentially via `/workspace/research/STRC6/run_low_d5.sh 3000` (which logs peak RSS via `RUSAGE_CHILDREN` and wall time); their `.olean` artifacts under `/tmp/cckp43/CCKP43/` were verified intact by SHA-256 checksum before resuming.
- `PathLemma.lean`, `BipartitePath.lean`, `Claims44_45.lean`, `Claim46_Main.lean`, and `Sanity.lean` were compiled sequentially one-at-a-time via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` (`lean -j1 -M 3000 -s 65536 -R /workspace/research/STRC6/cckp43/src -o /tmp/cckp43/CCKP43/<Mod>.olean ...`), which logs `peak_anon_shmem` (MB) and `START`/`LEAN_END` timestamps in `/workspace/research/STRC6/run_low_lean.log`.

| Module | Status | LOC | `rc` | Errors / Warnings | Wall Time (s) | Peak Memory | `.olean` Size (`/tmp/cckp43/CCKP43/`) |
|---|---|---:|---:|---|---:|---:|---:|
| [Defs.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/Defs.lean) | Compiled | 549 | 0 | 0 / 0 | 2.294 | 1,960,536 KB (1,914.6 MB RSS) | 1,069,360 bytes |
| [Special.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/Special.lean) | Compiled | 656 | 0 | 0 / 0 | 2.635 | 1,971,464 KB (1,925.3 MB RSS) | 1,237,600 bytes |
| [PathLemma.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/PathLemma.lean) | Compiled | 746 | 0 | 0 / 0 | 6.422 | 222 MB (`peak_anon_shmem`) | 2,290,264 bytes |
| [BipartitePath.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/BipartitePath.lean) | Compiled | 290 | 0 | 0 / 0 | 3.047 | 155 MB (`peak_anon_shmem`) | 650,520 bytes |
| [Claims44_45.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/Claims44_45.lean) | Compiled | 838 | 0 | 0 / 0 | 7.910 | 260 MB (`peak_anon_shmem`) | 2,371,480 bytes |
| [Claim46_Main.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/Claim46_Main.lean) | Compiled | 735 | 0 | 0 / 0 | 6.808 | 226 MB (`peak_anon_shmem`) | 1,902,912 bytes |
| [Sanity.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/Sanity.lean) | Compiled | 465 | 0 | 0 / 0 | ~8 (08:36:31–08:36:39 PST) | 232 MB (`peak_anon_shmem`) | 1,414,832 bytes |

Total Lean source size: **4,279 LOC** across 7 modules. Peak memory remained well below the `2,500 MB` RSS threshold across the entire build.

---

## 2. Read-Only Protection, Filesystem & Static Hygiene Checks

- **Immutable spec/proof locks (`sha256sum -c` in `/workspace/research/STRC6/cckp43`):**
  - `PLAN.md: OK`
  - `CORRECTED_PROOF_v2.md: OK`
  - `CORRECTED_PROOF_v2_REVIEW.md: OK`
- **No `.olean` files in `STRC6/cckp43/`:**
  - `find /workspace/research/STRC6/cckp43 -name '*.olean'` returned **0 files**; all `.olean` artifacts reside strictly under `/tmp/cckp43/CCKP43/`.
- **Workspace write isolation:**
  - Only `/workspace/research/STRC6/cckp43/src/CCKP43/*.lean`, `BUILD_PROGRESS.md`, `BUILD_REPORT.md`, `HASHES.sha256`, `/tmp/cckp43/`, and wrapper telemetry `/workspace/research/STRC6/run_low_lean.log` were written/updated.
- **Static hygiene scan across `/workspace/research/STRC6/cckp43/src/CCKP43/*.lean`:**
  - `PLAN.md §4.3` regex (`\b(sorry|admit|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque|debug)\b|axiom |import Mathlib\.Tactic|import Mathlib$|#eval`): **0 matches (`CLEAN_43`)**.
  - Extra checks (`set_option|local instance`): **0 matches (`CLEAN_EXTRA`)**.

---

## 3. `#print axioms` Output Across All 7 Modules

Every exported declaration (`50 / 50`) uses exclusively standard Lean axioms `⊆ {propext, Classical.choice, Quot.sound}` (with `StrongAdj`, `altList_length`, `altList_nodup` using `[propext, Quot.sound]`):

### `Defs.lean`
```text
'CCKP43.StrongAdj' depends on axioms: [propext, Quot.sound]
'CCKP43.IsStrongCliqueSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.IsMatchingSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.strongAdj_iff_lineGraph_edist_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.isMatchingSet_of_subgraph_isMatching' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.exists_subgraph_isMatching_of_isMatchingSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.list_to_isCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.glue_path_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.isCycle_exists_two_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Special.lean`
```text
'CCKP43.IsXMPath.end_mate_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.IsXMPath.end_ne_start_and_mate' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.IsXMPath.end_edge_ne_start_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.specialA_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.specialA_disjoint_mates' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.obs41_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.obs41_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.special_card4_has_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.special_card5_has_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `PathLemma.lean`
```text
'CCKP43.xmPath_prepend_nonM' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.xmPath_lift_from_mate' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.mate_has_nbr_of_isolated_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.mate_has_nbr_of_isolated' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.lem_path1' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.xmPath_failure_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `BipartitePath.lean`
```text
'CCKP43.insertChain_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.redei_hamiltonian_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.altList_length' depends on axioms: [propext, Quot.sound]
'CCKP43.altList_isChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.altList_nodup' depends on axioms: [propext, Quot.sound]
'CCKP43.bipartite_matching_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Claims44_45.lean`
```text
'CCKP43.IsTransversal' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim44_P3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim44_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim44_transversal_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim45_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim45_P3_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim45_transversal_no_P3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Claim46_Main.lean`
```text
'CCKP43.claim46_edge_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.claim46_transversal_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.exists_large_transversal' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.cckp_lemma43_subgraph' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Sanity.lean`
```text
'CCKP43.hairyK5_matching_decide' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.hairyK_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.positive_nonvacuity_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.k2_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'CCKP43.subgraph_nonvacuity_k3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Anti-Vacuity (`S1–S5`) & Signature Fidelity Log

- **`Sanity.lean` (`S1–S5`) compiled cleanly (`rc = 0`, `0` errors, `0` warnings):**
  - **S1 (`hairyK5_matching_decide`):** `k = 3`, `Fin 10` witness verified by `decide` and passed through `cckp_lemma43_fin`, attaining `|M| = 5 ≤ 2*3 - 1`.
  - **S2 (`hairyK_tight`):** General `hairyK k` construction proving exact tightness `|M| = 2*k - 1` for every `k ≥ 3`.
  - **S3 (`positive_nonvacuity_k3`):** `k = 3`, `Fin 12` witness instantiating `cckp_lemma43` to produce a concrete `Walk.IsCycle` of length `6`.
  - **S4 (`k2_counterexample`):** Explicit `Fin 8` `x₁`-special strong-clique matching of size `4 = 2*2` that is `C₄`-free, establishing necessity of `3 ≤ k`.
  - **S5 (`subgraph_nonvacuity_k3`, per `CORRECTED_PROOF_v2.md` Note D7):** Explicit `S : hairyK5.Subgraph` satisfying `S.IsMatching` with 5 edges inside `hairyK5`, confirming `cckp_lemma43_subgraph` is non-vacuous.
- **Signature fidelity (`PLAN.md §1.3` + `CORRECTED_PROOF_v2.md` Notes D5/D7/D8):**
  - All exported signatures in `Defs.lean` (`StrongAdj`, `IsStrongCliqueSet`, `IsMatchingSet`, `strongAdj_iff_lineGraph_edist_le_two`, `isMatchingSet_of_subgraph_isMatching`, `exists_subgraph_isMatching_of_isMatchingSet`) and `Claim46_Main.lean` (`cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, `cckp_lemma43_subgraph`) match `PLAN.md §1.3` verbatim.
  - Per Note D5 of `CORRECTED_PROOF_v2.md`, internal theorem `claim46_transversal_indep` explicitly includes `(hW3 : 3 ≤ W.card)`.
  - Per Note D8(b), `open scoped Classical` is active for `cckp_lemma43_subgraph` (as well as `lem_path1` / `xmPath_failure_cases`).

---

## 5. Frozen Checksums

Relative-path SHA-256 checksums for all 7 `.lean` files and `BUILD_REPORT.md` are recorded in [HASHES.sha256](file:///workspace/research/STRC6/cckp43/HASHES.sha256) (verified via `(cd /workspace/research/STRC6/cckp43 && sha256sum -c HASHES.sha256)`).

Compiled `/tmp/cckp43/CCKP43/*.olean` checksums:
- `/tmp/cckp43/CCKP43/Defs.olean`: `aace9a70e0f7a758d336eb02558116f47325e0be30e22878614bd24d9aaa902d`
- `/tmp/cckp43/CCKP43/Special.olean`: `a5423b0a36b04e264e49a842df6b157bfc01747261b2e864ec3ba97c9d99978c`
- `/tmp/cckp43/CCKP43/PathLemma.olean`: `10d2ccaed3e9eea1313ce15d003c2bb47da59dcb59e1c319175ade2fc9541bac`
- `/tmp/cckp43/CCKP43/BipartitePath.olean`: `1321ab3fdf5eb70f3c48132c17b02b42899e4d48804dd9c5f28c21f146425852`
- `/tmp/cckp43/CCKP43/Claims44_45.olean`: `73621e4cbd79709422f99f3add586dd49d3d62d76fd02a0236af65c7a3e24851`
- `/tmp/cckp43/CCKP43/Claim46_Main.olean`: `1586206f12ac7da71dc1a58671033a54c80b67283b40729fcda5e3796e7d7c14`
- `/tmp/cckp43/CCKP43/Sanity.olean`: `d7697ac1df800eeb38af93058187135e49c8ef9d75ed68cc264f0826e478a7e4`

Status: READY FOR VERIFY
