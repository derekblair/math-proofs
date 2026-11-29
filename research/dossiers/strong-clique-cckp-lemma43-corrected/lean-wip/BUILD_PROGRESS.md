# CCKP43 Lean 4 Build Progress

## 1. Compiled Modules (`.olean` under `/tmp/cckp43/CCKP43/`)

| Module | rc | LOC | Time (s) | Peak RSS (MB) | `.olean` Size (bytes) | Axioms |
|---|---:|---:|---:|---:|---:|---|
| `Defs.lean` | 0 | 549 | 2.294 | 1914.6 | 1,069,360 | `propext`, `Classical.choice`, `Quot.sound` (`StrongAdj`: `propext`, `Quot.sound`) |
| `Special.lean` | 0 | 656 | 2.635 | 1925.3 | 1,237,600 | `propext`, `Classical.choice`, `Quot.sound` |

### Compiled Axiom Details (`#print axioms`)
- `Defs.lean`: `StrongAdj`, `IsStrongCliqueSet`, `IsMatchingSet`, `strongAdj_iff_lineGraph_edist_le_two`, `isMatchingSet_of_subgraph_isMatching`, `exists_subgraph_isMatching_of_isMatchingSet`, `list_to_isCycle`, `glue_path_cycle`, `isCycle_exists_two_adj` — all `⊆ {propext, Classical.choice, Quot.sound}` (`0` warnings, `0` errors).
- `Special.lean`: `IsXMPath.end_mate_not_mem`, `IsXMPath.end_ne_start_and_mate`, `IsXMPath.end_edge_ne_start_edge`, `specialA_card`, `specialA_disjoint_mates`, `obs41_a`, `obs41_b`, `special_card4_has_C6`, `special_card5_has_triangle` — all `⊆ {propext, Classical.choice, Quot.sound}` (`0` warnings, `0` errors).

## 2. Authored But Uncompiled Modules

| Module | LOC | Static Hygiene | Status |
|---|---:|---|---|
| `PathLemma.lean` | 712 | `CLEAN_HYGIENE` (0 banned matches) | Authored in full (`xmPath_prepend_nonM`, `xmPath_lift_from_mate`, `mate_has_nbr_of_isolated_edge`, `mate_has_nbr_of_isolated`, `lem_path1`, `xmPath_failure_cases`). Build job (`run_low_d5.sh 3000`) blocked on the `memacct.py` memory gate (`MemAvailable=2701..2824 MB`, `effective_free=-1219..-1206 MB < need=4500`, host balloon) before `lean` started, and was cancelled per orchestrator instruction. |

## 3. Not Yet Authored / Uncompiled Modules

1. `BipartitePath.lean` (`PLAN.md §2.3` Module 4: `insertChain_spec`, `redei_hamiltonian_path`, `altList`, `bipartite_matching_cycle`)
2. `Claims44_45.lean` (`PLAN.md §2.3` Module 5: `IsTransversal`, `claim44_P3`, `claim44_part2_forces_adj`, `claim44_triangle`, `claim44_transversal_indep`, `claim45_aux`, `claim45_P3_primes`, `claim45_transversal_no_P3`)
3. `Claim46_Main.lean` (`PLAN.md §2.3` Module 6 + `§1.3`: `claim46_subcase1`, `claim46_subcase2`, `claim46_edge_primes`, `claim46_transversal_indep`, `exists_large_transversal`, `cckp_lemma43`, `cckp_lemma43_card_le`, `cckp_lemma43_mathlib`, `cckp_lemma43_fin`, `cckp_lemma43_subgraph`)
4. `Sanity.lean` (`PLAN.md §2.3` Module 7 + `§3.1` + `CORRECTED_PROOF_v2.md` Note D7: S1 `hairyK5_matching_decide`, S2 `hairyK_tight`, S3 `positive_nonvacuity_k3`, S4 `k2_counterexample`, S5 `subgraph_nonvacuity_k3`)
5. Final hygiene scan, `BUILD_REPORT.md` (`Status: READY FOR VERIFY`), and `HASHES.sha256`.

## 4. Exact SHA-256 Checksums of Existing Files
- `src/CCKP43/Defs.lean`: `89be60916a0a4142e19f9d141c19a6d434d97cb2020d89881a3bb980eed2631c`
- `src/CCKP43/Special.lean`: `458aec9d157c49de11fc1800a2a8513da7cc37a405d2b7ebfc8e1ea33f63eda8`
- `src/CCKP43/PathLemma.lean`: `ebd3b72affb8fb2971f5c7433dadf8c0c0cba521039340c842d707bcd5e4292a`
- `/tmp/cckp43/CCKP43/Defs.olean`: `aace9a70e0f7a758d336eb02558116f47325e0be30e22878614bd24d9aaa902d`
- `/tmp/cckp43/CCKP43/Special.olean`: `a5423b0a36b04e264e49a842df6b157bfc01747261b2e864ec3ba97c9d99978c`

## 5. Exact Next Step for Resuming Session

1. Verify `python3 /workspace/research/sched/memacct.py 4500` passes (`effective_free >= 0`), and verify `Defs.olean` and `Special.olean` exist in `/tmp/cckp43/CCKP43/` (if `/tmp/cckp43` was cleared, recompile `Defs` and `Special` first using the `PLAN.md §4.2` sequential command through `/workspace/research/STRC6/run_low_d5.sh 3000`).
2. Compile `src/CCKP43/PathLemma.lean` via `/workspace/research/STRC6/run_low_d5.sh 3000` (`lean -j1 -M 3000 -s 65536 -R /workspace/research/STRC6/cckp43/src -o /tmp/cckp43/CCKP43/PathLemma.olean /workspace/research/STRC6/cckp43/src/CCKP43/PathLemma.lean`), fix any elaboration issues, and record the successful build in this file.
3. Proceed one module at a time in DAG order: `BipartitePath.lean` -> `Claims44_45.lean` -> `Claim46_Main.lean` -> `Sanity.lean` (including S5 `subgraph_nonvacuity_k3` per Note D7 and `open scoped Classical` consistency per Note D8 / Review F1), compiling immediately after each module and logging progress here.
4. Run the `PLAN.md §4.3` static hygiene scan (`0` matches) and verify all `#print axioms` outputs, then write `BUILD_REPORT.md` (`Status: READY FOR VERIFY`) and `HASHES.sha256` per `PLAN.md §4.4`.
