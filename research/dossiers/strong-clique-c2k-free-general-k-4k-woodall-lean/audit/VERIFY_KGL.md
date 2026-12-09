# Independent Verification Report: `KGLow` (`STRC6/kglow/VERIFY_KGL.md`)

- **Verifier:** Fresh independent session (hostile/strict audit; zero reuse of `/tmp/KGLOW*`, `/tmp/KGEN*`, or `/tmp/kgv`)
- **Date:** 2026-11-30
- **Toolchain:** `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh` (strictly sequential)
- **Isolated Verification Root:** `/tmp/kglv/` (`src/`, `olean/`, `setup/`, `audit/`, `tamper/`)

---

## 1. Input Checksums & Workspace Cleanliness

### 1.1 Source & Specification Checksums
- `cd /workspace/research/STRC6/kglow && sha256sum -c HASHES.sha256`: **40/40 OK** (`src/KGLow/*.lean`; exact match with all 40 files present under `kglow/src/`, zero unlisted files).
- `cd /workspace/research/STRC6/kgen && sha256sum -c HASHES.sha256`: **33/33 OK** (upstream `KGen` sources intact and unmodified).
- Specification checksums:
  - `PROOF_R1.md.sha256`: **OK** (`77f870e4996e193a3c61242629172d9f7a6b7eed0dfbd3d38bec6e2d38507d7f`)
  - `PLAN_KGL.md.sha256`: **OK** (`8660aa65a676dd93c3069f5b899030c08cd98471f82b29c34cb5c52c841f9444`)
  - `CRITIQUE_KGL.md.sha256`: **OK** (`86df0eaed6f74333c9ce44a4ea8d0ca0c17d22133f3cda4d97852850df1fddc9`)
  - `PLAN_KGL_ERRATA.md.sha256` (checked from `/workspace/research/STRC6`, as file records path `kglow/PLAN_KGL_ERRATA.md`): **OK** (`42e74e4fad7dec7f5089acb2bad823f2452e22183b348ef06179d7bbbf952596`)
  - `KGLOW.md.sha256`: **OK** (`71e956f2a85f4e20c400cb5d69343ba6d1ce078a2ba208771967a3ca8aabbf23`)

### 1.2 Workspace Artifact Cleanliness
- `find /workspace/research/STRC6/kglow -name '*.olean' -o -name '*.ir' -o -name '*.setup.json' -o -name '*.ilean' -o -name '*.c'`: **0 files** (completely clean).
- `find /workspace/research/STRC6/kgen -name '*.olean' -o -name '*.ir' -o -name '*.setup.json'`: **0 files** (completely clean).
- No `.olean` or build artifacts created by this verification anywhere on `/workspace`.

---

## 2. Independent From-Scratch Rebuild & `.olean` Hash Parity

- **Method:** Copied ONLY `.lean` sources (40 `KGLow` modules + 21 transitively imported frozen `KGen` modules discovered by our own header parser and topological sort) into `/tmp/kglv/src/`. Generated fresh `--setup` JSONs in `/tmp/kglv/setup/` referencing ONLY `/tmp/kglv/olean/` and `/tmp/mlp.txt` (verified `0` references to `/tmp/KGLOW*`, `/tmp/KGEN*`, `/tmp/kgv`, or `/tmp/kg_mine`). Compiled all 61 modules strictly sequentially one at a time via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600 /home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -j1 -M 1400 -s 65536 -DElab.async=false --setup=... -R /tmp/kglv/src -o /tmp/kglv/olean/...`.
- **Result:** **61/61 compiled with `rc = 0`**, **0 warnings/stdout/stderr on all 40 `KGLow` modules** (0 stderr on all 21 `KGen` modules; `KGen` stdout is solely its own pre-existing `#print axioms` lines).
- **Memory (`PassMax = max(VmHWM, ru_maxrss)` measured independently via `/proc/<pid>/status` and isolated `fork()` `RUSAGE_CHILDREN`):**
  - Policy: `≤ 1000.0 MiB` per module -> **61/61 PASS (`0` modules over 1000 MiB)**.
  - Overall peak: **`923.9 MiB`** (`KGLow.Woodall_VineMin`, `VmHWM = 923.9 MiB`, `ru_maxrss = 923.9 MiB`).
  - Second highest: **`918.0 MiB`** (`KGLow.Woodall_VineAlt`); third highest: **`897.5 MiB`** (`KGLow.Staircase_Realize`).
  - `KGen` peak: **`849.4 MiB`** (`KGen.CCKP43M.PathLemma_B`).
- **Bit-for-Bit `.olean` Hash Parity:**
  - vs `STRC6/kglow/OLEAN_HASHES_build.sha256`: **61/61 IDENTICAL (`0` mismatches)**.
  - vs `STRC6/kgen/OLEAN_HASHES_build.sha256` (reused 21 `KGen` modules): **21/21 IDENTICAL (`0` mismatches)**.

| # | Module | rc | Wall | VmHWM (MiB) | ru_maxrss (MiB) | PassMax (MiB) | Rebuilt `.olean` SHA-256 Prefix |
|---:|---|---:|---:|---:|---:|---:|---|
| 1 | `KGen.CCKP43M.Defs_A` | 0 | 1.80s | 799.7 | 807.4 | 807.4 | `307c4424c9bf` |
| 2 | `KGen.CCKP43M.Defs_B` | 0 | 1.68s | 801.6 | 809.8 | 809.8 | `41deb6988438` |
| 3 | `KGen.CCKP43M.BipartitePath` | 0 | 2.29s | 813.7 | 816.2 | 816.2 | `ca4e8def41f9` |
| 4 | `KGen.CCKP43M.Special_A` | 0 | 2.14s | 811.4 | 819.6 | 819.6 | `358a8a4f2f9f` |
| 5 | `KGen.CCKP43M.Special_B` | 0 | 2.02s | 811.4 | 811.4 | 811.4 | `56a1fbc8c5ce` |
| 6 | `KGen.CCKP43M.PathLemma_A` | 0 | 1.95s | 816.2 | 816.5 | 816.5 | `a822d9149d22` |
| 7 | `KGen.CCKP43M.PathLemma_B` | 0 | 3.77s | 848.0 | 849.4 | 849.4 | `52153611dc26` |
| 8 | `KGen.CCKP43M.Claims44_Helpers` | 0 | 2.10s | 815.4 | 822.4 | 822.4 | `30d512f22ba7` |
| 9 | `KGen.CCKP43M.Claim44` | 0 | 3.62s | 838.3 | 838.3 | 838.3 | `92de50dfb464` |
| 10 | `KGen.CCKP43M.Claim45` | 0 | 2.56s | 814.7 | 823.1 | 823.1 | `12172ad98f4b` |
| 11 | `KGen.CCKP43M.Claim46_Sub1` | 0 | 2.25s | 817.7 | 820.6 | 820.6 | `812b4a3eb9b7` |
| 12 | `KGen.CCKP43M.Claim46_Sub2` | 0 | 3.29s | 828.1 | 831.7 | 831.7 | `67eaed548354` |
| 13 | `KGen.CCKP43M.Main` | 0 | 1.90s | 809.3 | 810.2 | 810.2 | `8e83c1a800a7` |
| 14 | `KGen.CycleInterp_Perm` | 0 | 5.35s | 783.7 | 783.7 | 783.7 | `2b2643bfdf67` |
| 15 | `KGen.CycleInterp_Main` | 0 | 5.64s | 801.2 | 801.2 | 801.2 | `79f5e8060b37` |
| 16 | `KGen.Defs` | 0 | 1.32s | 800.6 | 804.2 | 804.2 | `e2fdb5827189` |
| 17 | `KGen.HamAvg` | 0 | 2.05s | 806.6 | 806.6 | 806.6 | `0aa0530eca26` |
| 18 | `KGen.Step5Bipartite` | 0 | 1.95s | 818.1 | 818.1 | 818.1 | `15750bbb6758` |
| 19 | `KGen.TutteBergeEasy` | 0 | 2.35s | 815.1 | 816.3 | 816.3 | `c6d9c05bd501` |
| 20 | `KGen.TutteBerge` | 0 | 2.40s | 834.7 | 834.7 | 834.7 | `f4f7dc61e3ae` |
| 21 | `KGen.UnifiedAccounting` | 0 | 2.68s | 824.8 | 827.8 | 827.8 | `d4440319c23e` |
| 22 | `KGLow.CliquePaddedWoodall_Core` | 0 | 3.59s | 835.2 | 835.2 | 835.2 | `51fa4f57a519` |
| 23 | `KGLow.K4_PathSplit` | 0 | 1.35s | 792.4 | 792.4 | 792.4 | `729fe9630121` |
| 24 | `KGLow.K4_PathFree` | 0 | 3.35s | 839.6 | 840.0 | 840.0 | `215a901cdc0f` |
| 25 | `KGLow.K4_P7Free` | 0 | 4.61s | 838.2 | 838.2 | 838.2 | `67f349cf5e8a` |
| 26 | `KGLow.No3T_Compl` | 0 | 1.83s | 815.7 | 817.8 | 817.8 | `eb6348124b51` |
| 27 | `KGLow.Staircase_Arith` | 0 | 4.04s | 322.4 | 322.4 | 322.4 | `14e0989fbe3c` |
| 28 | `KGLow.No3T_Accounting` | 0 | 3.34s | 832.7 | 837.4 | 837.4 | `f73f5b8fdcd4` |
| 29 | `KGLow.CliquePaddedWoodall` | 0 | 3.59s | 846.1 | 846.1 | 846.1 | `03fc7d45ef38` |
| 30 | `KGLow.LargeT_CPW` | 0 | 3.19s | 849.3 | 849.3 | 849.3 | `456244273c2e` |
| 31 | `KGLow.Staircase_Case2a` | 0 | 1.41s | 802.6 | 802.6 | 802.6 | `f67b016fc96e` |
| 32 | `KGLow.Staircase_Expand` | 0 | 2.58s | 833.5 | 833.5 | 833.5 | `fe82f81776d0` |
| 33 | `KGLow.Step5Bipartite_Sharp` | 0 | 2.29s | 827.9 | 827.8 | 827.9 | `71e453c3d75c` |
| 34 | `KGLow.Staircase_Realize` | 0 | 3.80s | 897.5 | 897.4 | 897.5 | `4151d07e0e66` |
| 35 | `KGLow.Staircase_Ham` | 0 | 2.40s | 829.7 | 833.9 | 833.9 | `36e21ac85832` |
| 36 | `KGLow.Staircase_Case2Lower` | 0 | 2.40s | 846.0 | 846.0 | 846.0 | `65f23db272c2` |
| 37 | `KGLow.Staircase_Case2b` | 0 | 1.10s | 793.1 | 798.4 | 798.4 | `f7105509400d` |
| 38 | `KGLow.Staircase_Case2` | 0 | 0.98s | 796.2 | 796.3 | 796.3 | `9df79e7b6818` |
| 39 | `KGLow.Staircase_Refute` | 0 | 1.76s | 819.6 | 819.6 | 819.6 | `a853d853fbb1` |
| 40 | `KGLow.K4_KST_N15` | 0 | 2.55s | 825.3 | 828.0 | 828.0 | `858d7888a62b` |
| 41 | `KGLow.Main_Parametric` | 0 | 1.04s | 790.4 | 797.9 | 797.9 | `bf87d7d23731` |
| 42 | `KGLow.Stability_Parametric` | 0 | 2.07s | 825.0 | 825.8 | 825.8 | `72b8b2cb5ab5` |
| 43 | `KGLow.Woodall_Gaps` | 0 | 1.90s | 717.7 | 718.6 | 718.6 | `550e23a7c763` |
| 44 | `KGLow.Woodall_List` | 0 | 2.67s | 821.3 | 826.8 | 826.8 | `ce8c9d91bd2c` |
| 45 | `KGLow.Woodall_BondyPred` | 0 | 2.55s | 831.0 | 835.0 | 835.0 | `654c03b4cb1f` |
| 46 | `KGLow.Woodall_Bondy` | 0 | 2.40s | 812.7 | 818.5 | 818.5 | `395d9cbf7988` |
| 47 | `KGLow.Woodall_Path` | 0 | 1.92s | 806.4 | 806.4 | 806.4 | `a116a486769d` |
| 48 | `KGLow.Woodall_ExtDeg` | 0 | 5.10s | 877.2 | 877.2 | 877.2 | `8c08ae32204c` |
| 49 | `KGLow.Woodall_OpenSeg` | 0 | 3.44s | 843.9 | 843.9 | 843.9 | `8e69768a842d` |
| 50 | `KGLow.Woodall_VineCore` | 0 | 3.32s | 835.2 | 835.2 | 835.2 | `7341e2dc312f` |
| 51 | `KGLow.Woodall_VineExist` | 0 | 4.80s | 864.5 | 864.5 | 864.5 | `5137985932a6` |
| 52 | `KGLow.Woodall_VineMin` | 0 | 6.86s | 923.9 | 923.9 | 923.9 | `e64f57ec3c1f` |
| 53 | `KGLow.Woodall_VineAlt` | 0 | 6.00s | 918.0 | 918.0 | 918.0 | `6e529c8b022c` |
| 54 | `KGLow.Woodall_Vine` | 0 | 2.83s | 835.4 | 836.6 | 836.6 | `ac73ceaee23e` |
| 55 | `KGLow.Woodall_Dirac` | 0 | 2.98s | 816.2 | 820.5 | 820.5 | `87fc63408d14` |
| 56 | `KGLow.Woodall_WeakPancyclic` | 0 | 1.83s | 796.2 | 798.8 | 798.8 | `fd110a305391` |
| 57 | `KGLow.Woodall_Thm4` | 0 | 3.16s | 833.0 | 833.0 | 833.0 | `e2b5fe842ac2` |
| 58 | `KGLow.Main` | 0 | 1.04s | 797.0 | 796.6 | 797.0 | `59e2e8084caf` |
| 59 | `KGLow.Sanity_HairyK` | 0 | 2.80s | 841.4 | 841.4 | 841.4 | `2ffbd20069c6` |
| 60 | `KGLow.StabilityUnique_Iso` | 0 | 2.10s | 822.9 | 824.1 | 824.1 | `914267d06d9f` |
| 61 | `KGLow.StabilityUnique` | 0 | 2.38s | 829.6 | 830.1 | 830.1 | `ecf59b0f8393` |

---

## 3. Axioms, Hygiene Grep, and Artifact Cleanliness

### 3.1 Independent Verbatim `#print axioms`
Executed `/tmp/kglv/audit/CheckAxiomsAndPrint.lean` against `/tmp/kglv/olean/` (`rc = 0`, `1.17s`, `779.4 MiB`):

```
'KGLow.threshR1' does not depend on any axioms
'KGLow.woodall_thm4_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.woodall_thm4_c2kfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.erdos_gallai_cycle_edges_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.dirac_two_connected_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.two_connected_path_endpoint_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.bondy_pancyclic_of_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.exists_deg_le_half_outside_longest_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.pancyclic_le_cycle_of_edges_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.card_edges_le_hCPW_component' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.card_delGraph_edges_le_hCPW' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.largeT_cpw_bound_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.largeT_cpw_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.strongClique_bipartite_cut_le_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.common_neighbors_ge_of_nonadj_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.no3T_master_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.no3T_subset_compl_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2k_of_staircase_simpleCycle_2k' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.smallT_refute' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.smallT_extremal_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_le_of_woodall' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_stability_of_woodall' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.two_mul_card_edges_le_of_no_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c8free_n_le_15_edges_le_75' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.largeT_k4_bound_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c8free_strongClique_le_d14' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c8free_strongClique_le_maxDegree_d14' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c8free_strongClique_stability_d15' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c8free_strongClique_unique_d15' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_le_4k_sub_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_le_max_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_le_maxDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_le_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.hairyKDelta_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.hairyKDelta_attains_theoremR1' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.boundary_k3_d10' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.boundary_k4_d14' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.boundary_k8_d30' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.boundary_k9_d34' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.boundary_k10_d40' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.empty_graph_nonvacuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_unique_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_unique_4k_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every declaration is strictly within `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).

### 3.2 Comment-Stripped Hygiene Scan
Ran our own Lean comment-stripper (`/tmp/kglv/hygiene_and_diff.py`, stripping nested `/- ... -/` and `--` comments while preserving string literals) over all 40 `KGLow` files (`9,757` LOC, max `391` LOC in `Staircase_Arith.lean`, all `≤ 395` LOC) and all 21 reused `KGen` files:
- **`sorry`, `admit`, `native_decide`, `ofReduceBool`, `trustCompiler`, `axiom`, `implemented_by`, `extern`, `csimp`, `opaque`, `unsafe`, `partial`, `set_option`, `local instance`, `attribute [instance]`, `macro`, `elab`, `syntax`, `notation`, `import Mathlib$`, `Mathlib.Tactic`, `#eval`**: **0 hits** across all 40 `KGLow` files and all 21 reused `KGen` files.
- **`open scoped Classical`**: only 3 occurrences in `KGLow` (`No3T_Accounting.lean:19`, `CliquePaddedWoodall.lean:279`, `K4_KST_N15.lean:165`), each strictly scoped inside `section ClassicalBridge ... end ClassicalBridge` for `KGen.delGraph` / `KGen.inducedEdges` interop, with zero leakage to any headline module (`Main.lean`, `Main_Parametric.lean`, `Sanity_HairyK.lean`, `Stability_Parametric.lean`, `StabilityUnique.lean`, `Woodall_Thm4.lean`).
- **Global `instance` declarations**: only 1 in `KGLow`: `Sanity_HairyK.lean:52` `instance instDecidableRelHairyKDelta (k Δ : ℕ) : DecidableRel (hairyKDelta k Δ).Adj` (computable decidability for the concrete sharpness graph `hairyKDelta`, identical to frozen `KGen.Sanity_HairyK`).
- **`.olean` cleanliness on `/workspace`**: 0 `.olean`/`.ir`/`.setup.json` under `/workspace/research/STRC6/kglow/` and `/workspace/research/STRC6/kgen/` (and 0 written by verifier to `/workspace`).

---

## 4. Statement Fidelity Audit

### 4.1 Elaborated Definitions & Headline Statements (Independent Check)
From `/tmp/kglv/audit/CheckAxiomsAndPrint.out` and independent `/tmp/kglv/audit/AuditTypes.lean` (`rc = 0`, `1.59s`, `794.1 MiB`, **explicitly NO `open Classical` / `open scoped Classical` / `classical` tactic**):

```lean
def KGLow.threshR1 : ℕ → ℕ :=
  fun k => if k ≤ 9 then 4 * k - 2 else 22 * k / 5 - 4

def KGLow.hairyKDeltaAdj : (k Δ : ℕ) →
  Fin ((2 * k - 1) * (Δ + 3 - 2 * k)) → Fin ((2 * k - 1) * (Δ + 3 - 2 * k)) → Bool :=
  fun k Δ u v =>
    have c := 2 * k - 1;
    ↑u != ↑v &&
      (decide (↑u < c) && decide (↑v < c) ||
       decide (↑u < c) && decide (c ≤ ↑v) && decide (↑v % c = ↑u) ||
       decide (↑v < c) && decide (c ≤ ↑u) && decide (↑u % c = ↑v))
```

Side-by-side verification against the required mathematical statements:

| Declaration | Mathematical Specification | Elaborated Type Fidelity & Checks |
|---|---|---|
| `KGLow.threshR1` | `f(k) = 4k - 2` for `3 ≤ k ≤ 9`; `⌊22k / 5⌋ - 4` for `k ≥ 10` | **EXACT MATCH.** Verified `rfl` and concrete values `f(3)=10, f(4)=14, f(5)=18, f(6)=22, f(7)=26, f(8)=30, f(9)=34, f(10)=40, f(11)=44, f(12)=48, f(13)=53, f(14)=57, f(15)=62, f(20)=84`. No `ℕ`-subtraction underflow for `k ≥ 3`. |
| `KGLow.c2kfree_strongClique_le` | For all `k ≥ 3`, `Δ ≥ f(k)`, finite simple `C_{2k}`-free `G` with `maxDegree ≤ Δ`, strong clique `C ⊆ E(G)` (pairwise `lineGraph.edist ≤ 2`): `|C| ≤ (2k-1)(Δ-k+1)` | **EXACT MATCH.** Universe-polymorphic (`V : Type u_1`), pure Mathlib (`Fintype`, `SimpleGraph`, `DecidableRel G.Adj`, `maxDegree`, `Walk.IsCycle`, `edgeSet`, `lineGraph.edist`), **NO `[DecidableEq V]`**, **NO `WoodallThm4Prop` or extra hypotheses**. Since `k ≥ 3` and `Δ ≥ f(k) ≥ 4k-2 ≥ 10`, neither `2*k - 1` nor `Δ - k` underflows. |
| `KGLow.c2kfree_strongClique_le_4k_sub_2` | Same with explicit `3 ≤ k`, `k ≤ 9`, `4 * k - 2 ≤ Δ` | **EXACT MATCH.** Pure Mathlib, unconditional, no extra hypotheses. |
| `KGLow.c2kfree_strongClique_le_max_form` | Same with `max (4 * k - 2) (22 * k / 5 - 4) ≤ Δ` | **SOUND COROLLARY.** Note: `max (4k-2) (⌊22k/5⌋-4)` equals `31` at `k=8` and `35` at `k=9` (1 above `threshR1 8 = 30` and `threshR1 9 = 34`); exact `30` and `34` are proved unconditionally by `c2kfree_strongClique_le` and `_4k_sub_2`. |
| `KGLow.c2kfree_strongClique_le_maxDegree`, `_fin` | `Δ = G.maxDegree` and `V = Fin N` specializations | **EXACT MATCH.** Pure Mathlib, unconditional. |
| `KGLow.c8free_strongClique_le_d14`, `_maxDegree_d14` | `k = 4`, `Δ ≥ 14`, `C_8`-free (`p.length = 8`) -> `|C| ≤ 7 * (Δ - 3)` | **EXACT MATCH.** Note `7 * (Δ - 3) = (2*4 - 1) * (Δ - 4 + 1)`, no underflow for `14 ≤ Δ`, pure Mathlib, zero `Woodall` dependency. |
| `KGLow.hairyKDelta_sharp`, `hairyKDelta_attains_theoremR1`, `boundary_k3_d10`..`boundary_k10_d40`, `empty_graph_nonvacuity` | Exact sharpness `|C| = (2k-1)(Δ-k+1)` achieved by `C_{2k}`-free `H_{k, Δ}` of max degree `Δ`, instantiating the headline bound | **EXACT MATCH.** `H_{k, Δ}` has `2k-1` core clique vertices plus `(2k-1)(Δ+2-2k)` leaves (each core vertex has degree `(2k-2) + (Δ+2-2k) = Δ`; total edges `(2k-1)(k-1) + (2k-1)(Δ+2-2k) = (2k-1)(Δ-k+1)`). Boundary witnesses check `(3,10)->40`, `(4,14)->77`, `(8,30)->345`, `(9,34)->442`, `(10,40)->589`. |
| `KGLow.c2kfree_strongClique_stability`, `c8free_strongClique_stability_d15` | Linear-gap stability for `Δ ≥ f(k) + 1` (and zero-Woodall `k = 4, Δ ≥ 15`) when `|C| ≥ (2k-1)(Δ-k+1) - (Δ - f(k)) + 1` | **EXACT MATCH.** `(2k-2)*Δ - (2k-1)*(k-1) + (f(k)+1)` has `(2k-2)*Δ > (2k-1)*(k-1)` for all `k ≥ 3, Δ ≥ 4k-1`, so no `ℕ`-subtraction underflow; equals `(2k-1)(Δ-k+1) - (Δ - f(k)) + 1`. For `k = 4, Δ ≥ 15`, `6*Δ - 21 + 15 = 6*Δ - 6 = 7*(Δ-3) - (Δ-14) + 1`, no underflow. Only stability uses `[DecidableEq V]` (for `U.filter` / `Finset.univ.filter` in the existential conclusion). |
| `KGLow.c2kfree_strongClique_unique_extremal`, `_unique_4k_sub_1`, `c8free_strongClique_unique_d15` | Extremal uniqueness (`|C| = (2k-1)(Δ-k+1)` -> `fromEdgeSet C` induced on non-isolated vertices `≃g hairyKDelta k Δ`) for `Δ ≥ f(k)+1` (`4k-1` for `3 ≤ k ≤ 9`; `Δ ≥ 15` zero-Woodall for `k = 4`) | **EXACT MATCH.** Pure Mathlib `SimpleGraph.Iso` (`≃g`), **NO `[DecidableEq V]`**, unconditional. |
| `KGLow.woodall_thm4_cycles` | Woodall (1972) Thm 4: finite simple graph `F` on `n ≥ 3` vertices with `|E(F)| > ⌊n²/4⌋` has simple cycles of every length `3 ≤ ℓ ≤ ⌊(n+3)/2⌋` | **EXACT MATCH.** Universe-polymorphic (`W : Type u_1`), pure Mathlib (`Fintype.card W`, `F.edgeFinset.card`, `p.IsCycle ∧ p.length = ℓ`), zero `ℕ` subtractions. Benign `[DecidableEq W]` typeclass argument. |
| `KGLow.woodall_thm4_c2kfree` | For `k ≥ 3`, `n ≥ 4k - 3`, `C_{2k}`-free `F` has `|E(F)| ≤ ⌊n²/4⌋` | **EXACT MATCH.** For `k ≥ 3`, `4k - 3 ≥ 9` (no underflow) and `⌊((4k-3)+3)/2⌋ = 2k`, directly specializing `woodall_thm4_cycles`. |

- **Non-Vacuity & Universe Polymorphism:** In our independent `/tmp/kglv/audit/AuditTypes.lean`, we instantiated `KGLow.woodall_thm4_cycles` on `⊤ : SimpleGraph (ULift.{1} (Fin 4))` (`Type 1`, `n = 4, |E| = 6 > 4`, obtaining a triangle) and `KGLow.c2kfree_strongClique_le` on `⊥ : SimpleGraph (ULift.{1} (Fin 0))` (`Type 1`), alongside `hairyKDelta_attains_theoremR1` (positive non-empty graphs for all `k ≥ 3, Δ ≥ f(k)`).

### 4.2 Intermediate Lemma Chain Audit & KGen Port Diff Audit (Item 4b)

Audited all 40 `KGLow` modules directly against `PROOF_R1.md` and binding `PLAN_KGL_ERRATA.md` (`E1`–`E9`, `F1`):

1. **Woodall 1972 Thm 4 stack (15 modules: `Woodall_List`..`Woodall_Thm4`):**
   - `Woodall_List`: `IsCycleList` <-> Mathlib `Walk.IsCycle` (`listToCycle`, `cycleToList`), `floor_sq_div_four_sub_half`, `card_edgeFinset_induce_ne`, `cycSlice` — all exact and non-vacuous.
   - `Woodall_BondyPred` & `Woodall_Bondy`: full Bondy (1971) Lemma W1 (`bondy_pred_cycle` for `n-1`-cycle, `bondy_pancyclic_of_hamiltonian` for all `3 ≤ ℓ ≤ n`).
   - `Woodall_Path`, `Woodall_Gaps`, `Woodall_ExtDeg`, `Woodall_WeakPancyclic`: Lemma W2 (`exists_deg_le_half_outside_longest_cycle`) using longest exterior path + cyclic gap telescoping (`q = 0, 1, ≥ 2`) -> Corollary W3 (`pancyclic_le_cycle_of_edges_gt`).
   - `Woodall_OpenSeg`, `Woodall_VineCore`, `Woodall_VineExist`, `Woodall_VineMin`, `Woodall_VineAlt`, `Woodall_Vine`: Lemma W4 (`two_connected_path_endpoint_cycle`, `≥ min |P| (|S₁|+|S₂|)`). Confirmed **E7 (MINOR-1)**: boundary case `|S₁| = |S₂| = 1` uses connectedness of `F - P[1]` (`two_connected_single_edge_cycle` in `Woodall_VineCore.lean:17–55`) with no edge-deletion graph; overlapping Case B uses 8-line Min-Gap 2-Opt; non-overlapping Case A uses Fan-Path Sublemma W4.0 + minimal vine properties (i)–(iv) + alternating walks in both parities of vine length.
   - `Woodall_Dirac` & `Woodall_Thm4`: Corollary W5 (`dirac_two_connected_cycle`, `≥ min n (2s)`), Theorem W6 (`erdos_gallai_cycle_edges_le`, `2|E| ≤ (d-1)(n-1)` via strong induction on disconnected / cut-vertex / low-degree / 2-connected Dirac cases), Theorem W7 (`woodall_thm4_cycles`), Corollary W0 (`woodall_thm4_c2kfree`). Zero gaps, zero shortcuts.
2. **Wall 1 (`CliquePaddedWoodall_Core`, `CliquePaddedWoodall`, `LargeT_CPW`):**
   - Confirmed **E4**: `WoodallThm4Prop k` defined on `Fin n` (`Type 0`) and transported via `Fintype.equivFin` (`woodall_c2kfree_of_prop`) while public Woodall theorems stay universe-polymorphic.
   - Confirmed `padCliqueGraph_isC2kFree` (gluing `K_{r+1}` at `v₀` preserves `C_{2k}`-freeness when `r + 1 < 2k`), Lemma 3.1 (`card_edges_le_hCPW_component`), Lemma 3.2 (`hCPW_superadd`), Corollary 3.3 (`card_delGraph_edges_le_hCPW`), and Prop. 4.1 (`largeT_cpw_bound_slack` with slack `T * (Δ - (4k - 2))` for `k - 1 ≤ T ≤ 2k - 1` and `Δ ≥ 4k - 2`).
3. **Wall 2 (`Step5Bipartite_Sharp`, `No3T_Compl`, `No3T_Accounting`, `Staircase_Arith`..`Staircase_Refute`):**
   - `Step5Bipartite_Sharp`: Lemma 5.1 sharp private-cut bound `≤ k - 2` (`strongClique_bipartite_cut_le_sharp`) and `common_neighbors_ge_of_nonadj_sharp`.
   - `No3T_Compl` & `No3T_Accounting`: Confirmed **E6** public `card_edgeFinset_add_inducedEdges_le_delGraph` (no KGen edits or KGen private access), exact Lemma 5.2 identities (`card_extNbrs_add_scoreF_eq`, `no3T_master_ineq`, `no3T_subset_compl_bound`).
   - `Staircase_Arith`: Confirmed **E1 (MAJOR-1)** fixes encoded AND proved in Lean (`Staircase_Arith.lean:195` `sJ * (2 * d + 6)`, `Staircase_Arith.lean:234` `2 * (d * sJ)`), along with `lemma7_1_strict_deficit`, `b0_ham_margin`, `stability_shift_ge`, `lemma7_3_subcase2a`, `sublemma7_4_0_concavity`, and `lemma7_4_subcase2b` across all 3 regimes (`3 ≤ k ≤ 8`, `k = 9`, `k ≥ 10`).
   - `Staircase_Expand`, `Staircase_Realize`, `Staircase_Ham`, `Staircase_Case2Lower`, `Staircase_Case2a`, `Staircase_Case2b`, `Staircase_Case2`, `Staircase_Refute`: pure list insertion sort `sortRel`, greedy distinct realization `c2k_of_staircase_simpleCycle_2k`, strict-average `HamAvg` + `CycleInterp` bridge `exists_simpleCycle_2k_of_strict_avg`, and complete Case 1 (`b = 0`) / Case 2 (`b ≥ 1`, `m ≤ 2` vs `m ≥ 3`) refutation yielding `smallT_refute` and `smallT_extremal_structure` for all `T ≤ k - 2`.
4. **Zero-Woodall `k = 4, Δ ≥ 14` stack (`K4_PathSplit`, `K4_PathFree`, `K4_P7Free`, `K4_KST_N15`):**
   - Confirmed **E3 (MAJOR-3)**: `longest_path_cycle_splice` (`K4_PathFree.lean:17–122`) checks closing edge `P[p-1] ~ P[0]` first and uniformly reverses `P.take i` for `0 < i < p`, proving Lemma 9.2 (`two_mul_card_edges_le_of_no_path`, `2|E| ≤ (ℓ-2)n`) for all `ℓ ≥ 2`.
   - `K4_P7Free`: Corollary 9.3(1) (`c8free_n_le_15_edges_le_75`) via neighborhood `P_7`-freeness when `∃ v, deg v ≥ 11`.
   - `K4_KST_N15`: Lemma 9.1 discrete-tangent `K_{4,4}`-free KST (`h_K4` superadditive: `0, 3, 10, 21, 32, 45, 61, 75`) and **E2 (MAJOR-2)**: `largeT_k4_bound_slack` covers all `T ∈ {3, 4, 5, 6, 7}` with exact slack `T * (Δ - 14)` while `smallT_refute` covers `T ∈ {0, 1, 2}` — zero uncovered `T` cases.
5. **Independent Diff of Versioned `KGen` Copies & Deviations in `PORT_DIFF_LOG.md` / `BUILD_PROGRESS.md`:**
   - Diffed `/workspace/research/STRC6/kgen/src/KGen/{Sanity_HairyK,Stability,StabilityUnique}.lean` directly against `KGLow/{Sanity_HairyK,Stability_Parametric,StabilityUnique_Iso,StabilityUnique}.lean` (saved to `/tmp/kglv/diff_*.patch`).
   - Every diff matches `PORT_DIFF_LOG.md`'s taxonomy (`D-MOD`, `D-NS`, `D-THRESH`, `D-SPLIT` (**E5**), `D-VIS`), preserves core construction/isomorphism blocks verbatim, and strictly **strengthens** results (lower thresholds `5k-2 -> threshR1 k`, `5k-1 -> threshR1 k + 1`, `iso_hairyKDelta_of_structure` generalized `5k-1 ≤ Δ -> 2k-1 ≤ Δ`, added zero-Woodall `k=4` stability/uniqueness).
   - Reviewed `BUILD_PROGRESS.md` (`183` lines): documents only iterative compile fixes and **E8** memory splits (`Staircase_Refute` -> `Staircase_Ham` + `Staircase_Case2Lower` + `Staircase_Case2a` + `Staircase_Case2b` + `Staircase_Case2` + `Staircase_Refute`; `Sanity_HairyK` shared `boundary_witness` `rfl` numerals). No statement or proof was weakened.

---

## 5. Tamper Tests (Isolated Copies in `/tmp/kglv/tamper/`)

All 20 tamper tests were executed strictly sequentially against copies in `/tmp/kglv/tamper/` via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh`, leaving `/tmp/kglv/src` and `/tmp/kglv/olean` untouched.

### 5.1 Negative Tamper Edits (All Rejected with `rc = 1`)

| Test ID | Target Module & Mutation | rc | Outcome & First Kernel/Elaborator Diagnostic |
|---|---|---:|---|
| `TT1` | `Main.c2kfree_strongClique_le`: `(2 * k - 1)` -> `(2 * k - 2)` | 1 | **REJECTED** (`Main.lean:39`: `Type mismatch`) |
| `TT2a` | `Main.c2kfree_strongClique_le`: `threshR1 k ≤ Δ` -> `threshR1 k - 1 ≤ Δ` | 1 | **REJECTED** (`Main.lean:39`: `Application type mismatch`) |
| `TT2b` | `Main.c2kfree_strongClique_le_4k_sub_2`: `4 * k - 2 ≤ Δ` -> `4 * k - 3 ≤ Δ` | 1 | **REJECTED** (`Main.lean:53`: `Application type mismatch`) |
| `TT2c1` | `Staircase_Arith.lemma7_4_subcase2b`: `(threshR1 k.toNat : Int) ≤ Δ₀` -> `- 1 ≤ Δ₀` | 1 | **REJECTED** (`Staircase_Arith.lean:317`: `omega could not prove the goal`) |
| `TT2c2` | `Staircase_Arith.threshR1`: def lowered by 1 (`4k-3` / `22k/5-5`) | 1 | **REJECTED** (`Staircase_Arith.lean:30`: `Type mismatch`) |
| `TT2c3` | `Staircase_Refute.smallT_refute`: `threshR1 k ≤ Δ` -> `threshR1 k - 1 ≤ Δ` | 1 | **REJECTED** (`Staircase_Refute.lean:93`: `Application type mismatch`) |
| `TT2c4` | `Staircase_Arith.regimeII_twoQ1B_ge`: `34 ≤ Δ₀` -> `33 ≤ Δ₀` (`sD := Δ₀ - 33`) | 1 | **REJECTED** (`Staircase_Arith.lean:238`: `grind failed`) |
| `TT2d1` | `LargeT_CPW.largeT_cpw_arith`: `4 * k - 2 ≤ Δ` -> `4 * k - 3 ≤ Δ` (`Δ - (4k-3)`) | 1 | **REJECTED** (`LargeT_CPW.lean:23`: `omega could not prove the goal`) |
| `TT2d2` | `LargeT_CPW.largeT_cpw_bound`: `4 * k - 2 ≤ Δ` -> `4 * k - 3 ≤ Δ` | 1 | **REJECTED** (`LargeT_CPW.lean:118`: `Application type mismatch`) |
| `TT2d3` | `LargeT_CPW.largeT_cpw_arith` (no slack): `4 * k - 3 ≤ Δ` -> `(2k-1-T)Δ + hCPW k T ≤ (2k-1)(Δ-k+1)` | 1 | **REJECTED** (`LargeT_CPW.lean:27`: proof breaks; mathematically false at `T = k-1, Δ = 4k-3`) |
| `TT3a` | `Main.c2kfree_strongClique_le`: drop `hC2k` hypothesis | 1 | **REJECTED** (`Main.lean:38`: `Tactic assumption failed`) |
| `TT3b` | `Main.c2kfree_strongClique_le`: drop `hmax` hypothesis | 1 | **REJECTED** (`Main.lean:38`: `Tactic assumption failed`) |
| `TT5a` | `Woodall_Thm4.woodall_thm4_cycles`: `n*n/4 < |E|` -> `n*n/4 ≤ |E|` | 1 | **REJECTED** (`Woodall_Thm4.lean:327`: `omega could not prove the goal`) |
| `TT5b` | `Woodall_Thm4.woodall_thm4_cycles`: `ℓ ≤ (n+3)/2` -> `ℓ ≤ (n+3)/2 + 1` | 1 | **REJECTED** (`Woodall_Thm4.lean:329`: `Application type mismatch`) |
| `TT5c` | `Woodall_Thm4.woodall_thm4_cycles`: `3 ≤ ℓ` -> `2 ≤ ℓ` | 1 | **REJECTED** (`Woodall_Thm4.lean:329`: `Application type mismatch`) |
| `TT6a` | `K4_KST_N15.c8free_strongClique_le_d14`: `14 ≤ Δ` -> `13 ≤ Δ` | 1 | **REJECTED** (`K4_KST_N15.lean:287`: `Application type mismatch`) |
| `TT6b` | `K4_KST_N15.largeT_k4_arith`: `14 ≤ Δ` -> `13 ≤ Δ` (`Δ - 13`) | 1 | **REJECTED** (`K4_KST_N15.lean:235`: `Application type mismatch`) |
| `TT6c` | `K4_KST_N15.largeT_k4_arith` (no slack): `13 ≤ Δ` -> `(7-T)Δ + h_K4 T ≤ 7(Δ-3)` | 1 | **REJECTED** (`K4_KST_N15.lean:232`: `omega could not prove the goal`; false at `T = 7, Δ = 13` since `75 > 70`) |

### 5.2 Woodall `sorry` Axiom-Propagation Tests (Both Halves Verified)
Injected `sorry` into two deep lemmas covering both halves of the Woodall proof, rebuilt downstream modules into isolated `/tmp/kglv/tamper/*/olean/`, and ran `#print axioms`:

1. **`TT4a` (`sorry` in `KGLow.Woodall_Vine.two_connected_path_endpoint_cycle`, Dirac/Vine/Erdős–Gallai half):**
   ```
   'KGLow.woodall_thm4_cycles' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.woodall_thm4_c2kfree' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c2kfree_strongClique_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c2kfree_strongClique_le_4k_sub_2' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c2kfree_strongClique_stability' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c2kfree_strongClique_unique_extremal' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c8free_strongClique_le_d14' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```
2. **`TT4b` (`sorry` in `KGLow.Woodall_Bondy.bondy_pancyclic_of_hamiltonian`, Bondy/WeakPancyclic half):**
   ```
   'KGLow.woodall_thm4_cycles' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.woodall_thm4_c2kfree' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c2kfree_strongClique_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c2kfree_strongClique_le_4k_sub_2' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c2kfree_strongClique_stability' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c2kfree_strongClique_unique_extremal' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
   'KGLow.c8free_strongClique_le_d14' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

Both halves of the Woodall proof genuinely propagate `sorryAx` into `woodall_thm4_cycles`, `woodall_thm4_c2kfree`, and all unconditional general-`k` Route R1 headlines, stability, and uniqueness theorems, while `c8free_strongClique_le_d14` remains free of `sorryAx` (confirming its zero-Woodall proof path).

---

## 6. Final Summary & Verdict

All six independent verification gates passed with zero defects:
1. Input source and spec SHA-256 checksums: **100% OK** (40/40 `KGLow`, 33/33 `KGen`, 5/5 specs); zero `.olean` artifacts on `/workspace/research/STRC6/kglow` or `/workspace/research/STRC6/kgen`.
2. From-scratch isolated rebuild in `/tmp/kglv/`: **61/61 `rc = 0`**, zero warnings on all 40 `KGLow` modules, peak total RSS **`923.9 MiB ≤ 1000.0 MiB`**, **61/61** bit-for-bit `.olean` hash parity with `kglow/OLEAN_HASHES_build.sha256` and **21/21** with `kgen/OLEAN_HASHES_build.sha256`.
3. Axioms & hygiene: **45/45** declarations within `[propext, Classical.choice, Quot.sound]`, **0** comment-stripped hygiene violations.
4. Statement fidelity & intermediate chain audit: exact pure-Mathlib match for Route R1 (`threshR1 k`), `k = 4, Δ ≥ 14`, sharpness, stability, extremal uniqueness, and Woodall (1972) Theorem 4; zero extra hypotheses, zero vacuity, zero `ℕ`-subtraction traps; independent `AuditTypes.lean` (no `open Classical`) compiled `rc = 0`; all `PLAN_KGL_ERRATA.md` fixes (`E1`–`E8`) and `PORT_DIFF_LOG.md` port diffs independently verified.
5. Tamper tests: **18/18** negative mutations rejected with `rc = 1`; **2/2** Woodall `sorry` injections propagated `sorryAx` into all general-`k` and Woodall headlines while leaving zero-Woodall `c8free_strongClique_le_d14` clean.

Verdict: PASS
