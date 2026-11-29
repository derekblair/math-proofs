# Build Report (`STRC6/cckp43/` — Hydrogen Build)

> **Epistemic Status:** **BLOCKED (Incomplete / Resumable)** — Build halted during `PathLemma.lean` compilation because the host memory gate (`sched/memacct.py 4500`) closed due to host ballooning (`MemAvailable=2701..2824 MB`, `effective_free=-1219..-1206 MB < need=4500`) at ~21:45 PST. No verification or completion claim is made.

---

## 1. Sequential Build Summary (Partial)

Compiled sequentially via `/workspace/research/STRC6/run_low_d5.sh 3000` with `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -j1 -M 3000 -s 65536 -R /workspace/research/STRC6/cckp43/src`:

| Module | Status | LOC | `rc` | Errors / Warnings | Wall Time (s) | Peak RSS (KB / MB) | `.olean` Size (`/tmp/cckp43/CCKP43/`) |
|---|---|---:|---:|---|---:|---:|---:|
| [Defs.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/Defs.lean) | Compiled | 549 | 0 | 0 / 0 | 2.294 | 1,960,536 KB (1,914.6 MB) | 1,069,360 bytes |
| [Special.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/Special.lean) | Compiled | 656 | 0 | 0 / 0 | 2.635 | 1,971,464 KB (1,925.3 MB) | 1,237,600 bytes |
| [PathLemma.lean](file:///workspace/research/STRC6/cckp43/src/CCKP43/PathLemma.lean) | Authored, uncompiled | 712 | — | — | — | — | — |
| `BipartitePath.lean` | Not yet authored | — | — | — | — | — | — |
| `Claims44_45.lean` | Not yet authored | — | — | — | — | — | — |
| `Claim46_Main.lean` | Not yet authored | — | — | — | — | — | — |
| `Sanity.lean` | Not yet authored | — | — | — | — | — | — |

---

## 2. Read-Only Protection, Filesystem & Static Hygiene Checks

- **Checksums (`sha256sum -c` in `STRC6/cckp43/`):**
  - `PLAN.md: OK`
  - `CORRECTED_PROOF_v2.md: OK`
  - `CORRECTED_PROOF_v2_REVIEW.md: OK`
- **No `.olean` files in `STRC6/cckp43/`:** `find /workspace/research/STRC6/cckp43 -name '*.olean'` returned 0 files (`.olean` files exist only under `/tmp/cckp43/CCKP43/`).
- **Static hygiene regex scan** (`sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `opaque`, `debug`, `axiom `, `import Mathlib`, `#eval`, `set_option`, `local instance`) across `STRC6/cckp43/src/CCKP43/*.lean` (`Defs.lean`, `Special.lean`, `PathLemma.lean`): **0 matches (`CLEAN_HYGIENE`)**.
- **Orphan process check:** Confirmed no running `run_low_d5.sh` or `PathLemma` processes after cancelling the waiting build task.

---

## 3. Verbatim `#print axioms` Output (Compiled Modules Only)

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

---

## 4. Resumption Pointer

See [BUILD_PROGRESS.md](file:///workspace/research/STRC6/cckp43/BUILD_PROGRESS.md) for full details, SHA-256 checksums of all current `.lean` and `.olean` artifacts, and exact resumption instructions starting from `PathLemma.lean`.

Status: BLOCKED: memory gate closed at ~21:45 PST; resumable from BUILD_PROGRESS.md
