# KGLow Build Report (`STRC6/kglow/BUILD_REPORT.md`)

- **Package:** `KGLow` (Route R1 lowered general-`k` strong-clique theorem, unconditional `k = 4, Δ ≥ 14`, sharpness, linear-gap stability & `SimpleGraph.Iso` extremal uniqueness, and standalone Woodall 1972 Theorem 4)
- **Toolchain & Mathlib:** Lean `v4.33.1`, pinned Mathlib `0df444a3`, sequential compilation via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600` (`-j1 -M 1400 -s 65536 -DElab.async=false --setup=...`)
- **Cold Replay Root:** `/tmp/KGLOW_AUDIT` (command: `/workspace/research/STRC6/kglow/replay.sh --write-hashes`)
- **Modules:** `21` frozen read-only `KGen` modules + `40` `KGLow` modules = **`61/61` compiled (`rc=0`, zero warnings)**
- **Peak Memory (`PassMax = max(VmHWM, ru_maxrss)`):** **`924.3 MiB`** (`KGLow.Woodall_VineMin`, well within `1000.0 MiB`)
- **Source Footprint:** `40` `.lean` files under `kglow/src/KGLow/`, `9,757` total LOC, max **`391` LOC** (`KGLow.Staircase_Arith.lean`, within `≤ 395` LOC)
- **Live vs Cold `.olean` Parity:** `61/61` bit-for-bit identical (`OLEAN_HASHES_build.sha256` and `HASHES.sha256` verified)

---

## 1. Per-Module Cold Replay Telemetry (`Gate V1`)

### 1.1 Read-Only Reused `KGen` Dependency Closure (`21` modules)

| # | Module | rc | Wall | VmHWM (MiB) | ru_maxrss (MiB) | PassMax (MiB) | `.olean` SHA-256 Prefix |
|---:|---|---:|---:|---:|---:|---:|---|
| 1 | `KGen.CCKP43M.Defs_A` | 0 | 1.77s | 799.6 | 807.1 | 807.1 | `307c4424c9bf` |
| 2 | `KGen.CCKP43M.Defs_B` | 0 | 1.60s | 801.8 | 809.9 | 809.9 | `41deb6988438` |
| 3 | `KGen.CCKP43M.Special_A` | 0 | 1.89s | 811.7 | 819.8 | 819.8 | `358a8a4f2f9f` |
| 4 | `KGen.CCKP43M.Special_B` | 0 | 1.85s | 802.1 | 811.3 | 811.3 | `56a1fbc8c5ce` |
| 5 | `KGen.CCKP43M.PathLemma_A` | 0 | 1.79s | 806.4 | 816.4 | 816.4 | `a822d9149d22` |
| 6 | `KGen.CCKP43M.PathLemma_B` | 0 | 3.56s | 835.1 | 849.3 | 849.3 | `52153611dc26` |
| 7 | `KGen.CCKP43M.BipartitePath` | 0 | 2.20s | 816.0 | 816.3 | 816.3 | `ca4e8def41f9` |
| 8 | `KGen.CCKP43M.Claims44_Helpers` | 0 | 2.17s | 815.8 | 822.3 | 822.3 | `30d512f22ba7` |
| 9 | `KGen.CCKP43M.Claim44` | 0 | 3.51s | 823.9 | 838.4 | 838.4 | `92de50dfb464` |
| 10 | `KGen.CCKP43M.Claim45` | 0 | 2.62s | 811.4 | 823.2 | 823.2 | `12172ad98f4b` |
| 11 | `KGen.CCKP43M.Claim46_Sub1` | 0 | 2.59s | 812.0 | 820.4 | 820.4 | `812b4a3eb9b7` |
| 12 | `KGen.CCKP43M.Claim46_Sub2` | 0 | 3.29s | 831.5 | 831.5 | 831.5 | `67eaed548354` |
| 13 | `KGen.CCKP43M.Main` | 0 | 1.86s | 802.4 | 810.2 | 810.2 | `8e83c1a800a7` |
| 14 | `KGen.Defs` | 0 | 1.29s | 796.6 | 804.4 | 804.4 | `e2fdb5827189` |
| 15 | `KGen.TutteBergeEasy` | 0 | 2.90s | 812.7 | 816.5 | 816.5 | `c6d9c05bd501` |
| 16 | `KGen.TutteBerge` | 0 | 2.72s | 827.9 | 834.5 | 834.5 | `f4f7dc61e3ae` |
| 17 | `KGen.CycleInterp_Perm` | 0 | 5.37s | 784.4 | 784.0 | 784.4 | `2b2643bfdf67` |
| 18 | `KGen.CycleInterp_Main` | 0 | 6.04s | 798.2 | 800.9 | 800.9 | `79f5e8060b37` |
| 19 | `KGen.HamAvg` | 0 | 2.12s | 800.7 | 806.4 | 806.4 | `0aa0530eca26` |
| 20 | `KGen.Step5Bipartite` | 0 | 1.96s | 811.2 | 818.1 | 818.1 | `15750bbb6758` |
| 21 | `KGen.UnifiedAccounting` | 0 | 2.98s | 816.5 | 827.6 | 827.6 | `d4440319c23e` |

### 1.2 New `KGLow` Modules (`40` modules)

| # | Module | rc | Wall | VmHWM (MiB) | ru_maxrss (MiB) | PassMax (MiB) | `.olean` SHA-256 Prefix |
|---:|---|---:|---:|---:|---:|---:|---|
| 1 | `KGLow.Woodall_List` | 0 | 2.77s | 817.8 | 826.8 | 826.8 | `ce8c9d91bd2c` |
| 2 | `KGLow.Woodall_BondyPred` | 0 | 2.88s | 829.4 | 834.9 | 834.9 | `654c03b4cb1f` |
| 3 | `KGLow.Woodall_Bondy` | 0 | 2.73s | 811.1 | 818.4 | 818.4 | `395d9cbf7988` |
| 4 | `KGLow.Woodall_Path` | 0 | 2.04s | 806.3 | 806.3 | 806.3 | `a116a486769d` |
| 5 | `KGLow.Woodall_Gaps` | 0 | 2.53s | 713.0 | 718.7 | 718.7 | `550e23a7c763` |
| 6 | `KGLow.Woodall_ExtDeg` | 0 | 5.35s | 875.1 | 877.3 | 877.3 | `8c08ae32204c` |
| 7 | `KGLow.Woodall_WeakPancyclic` | 0 | 1.94s | 793.2 | 798.8 | 798.8 | `fd110a305391` |
| 8 | `KGLow.Woodall_OpenSeg` | 0 | 3.71s | 840.7 | 844.0 | 844.0 | `8e69768a842d` |
| 9 | `KGLow.Woodall_VineCore` | 0 | 3.42s | 826.9 | 835.3 | 835.3 | `7341e2dc312f` |
| 10 | `KGLow.Woodall_VineExist` | 0 | 5.16s | 856.6 | 864.4 | 864.4 | `5137985932a6` |
| 11 | `KGLow.Woodall_VineMin` | 0 | 7.78s | 924.3 | 924.0 | 924.3 | `e64f57ec3c1f` |
| 12 | `KGLow.Woodall_VineAlt` | 0 | 6.27s | 917.9 | 917.9 | 917.9 | `6e529c8b022c` |
| 13 | `KGLow.Woodall_Vine` | 0 | 3.07s | 824.5 | 836.7 | 836.7 | `ac73ceaee23e` |
| 14 | `KGLow.Woodall_Dirac` | 0 | 3.10s | 820.3 | 820.3 | 820.3 | `87fc63408d14` |
| 15 | `KGLow.Woodall_Thm4` | 0 | 3.25s | 833.0 | 833.0 | 833.0 | `e2b5fe842ac2` |
| 16 | `KGLow.Staircase_Arith` | 0 | 4.69s | 322.2 | 322.2 | 322.2 | `14e0989fbe3c` |
| 17 | `KGLow.Step5Bipartite_Sharp` | 0 | 3.52s | 818.0 | 827.9 | 827.9 | `71e453c3d75c` |
| 18 | `KGLow.No3T_Compl` | 0 | 1.96s | 818.1 | 818.1 | 818.1 | `eb6348124b51` |
| 19 | `KGLow.No3T_Accounting` | 0 | 3.42s | 830.8 | 837.4 | 837.4 | `f73f5b8fdcd4` |
| 20 | `KGLow.Staircase_Expand` | 0 | 2.84s | 833.5 | 833.5 | 833.5 | `fe82f81776d0` |
| 21 | `KGLow.Staircase_Realize` | 0 | 4.03s | 896.4 | 896.3 | 896.4 | `4151d07e0e66` |
| 22 | `KGLow.Staircase_Ham` | 0 | 2.56s | 833.9 | 833.9 | 833.9 | `36e21ac85832` |
| 23 | `KGLow.Staircase_Case2Lower` | 0 | 2.73s | 839.2 | 845.9 | 845.9 | `65f23db272c2` |
| 24 | `KGLow.Staircase_Case2a` | 0 | 1.54s | 792.4 | 802.6 | 802.6 | `f67b016fc96e` |
| 25 | `KGLow.Staircase_Case2b` | 0 | 1.09s | 791.4 | 798.5 | 798.5 | `f7105509400d` |
| 26 | `KGLow.Staircase_Case2` | 0 | 1.19s | 789.1 | 796.2 | 796.2 | `9df79e7b6818` |
| 27 | `KGLow.Staircase_Refute` | 0 | 1.96s | 815.1 | 819.8 | 819.8 | `a853d853fbb1` |
| 28 | `KGLow.CliquePaddedWoodall_Core` | 0 | 3.83s | 827.8 | 835.2 | 835.2 | `51fa4f57a519` |
| 29 | `KGLow.CliquePaddedWoodall` | 0 | 3.97s | 845.4 | 845.7 | 845.7 | `03fc7d45ef38` |
| 30 | `KGLow.LargeT_CPW` | 0 | 3.62s | 845.3 | 849.1 | 849.1 | `456244273c2e` |
| 31 | `KGLow.Main_Parametric` | 0 | 1.28s | 790.3 | 798.1 | 798.1 | `bf87d7d23731` |
| 32 | `KGLow.K4_PathSplit` | 0 | 1.61s | 786.0 | 792.4 | 792.4 | `729fe9630121` |
| 33 | `KGLow.K4_PathFree` | 0 | 3.38s | 839.9 | 839.9 | 839.9 | `215a901cdc0f` |
| 34 | `KGLow.K4_P7Free` | 0 | 4.07s | 833.5 | 838.5 | 838.5 | `67f349cf5e8a` |
| 35 | `KGLow.K4_KST_N15` | 0 | 2.68s | 826.6 | 828.1 | 828.1 | `858d7888a62b` |
| 36 | `KGLow.Stability_Parametric` | 0 | 2.26s | 820.3 | 826.0 | 826.0 | `72b8b2cb5ab5` |
| 37 | `KGLow.Main` | 0 | 1.08s | 796.6 | 796.6 | 796.6 | `59e2e8084caf` |
| 38 | `KGLow.Sanity_HairyK` | 0 | 2.94s | 833.2 | 841.2 | 841.2 | `2ffbd20069c6` |
| 39 | `KGLow.StabilityUnique_Iso` | 0 | 2.12s | 821.4 | 824.1 | 824.1 | `914267d06d9f` |
| 40 | `KGLow.StabilityUnique` | 0 | 2.40s | 817.9 | 830.0 | 830.0 | `ecf59b0f8393` |

---

## 2. Verbatim `#print axioms` (`Gate V2`)

```
'KGLow.woodall_thm4_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.woodall_thm4_c2kfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.strongClique_bipartite_cut_le_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.common_neighbors_ge_of_nonadj_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.no3T_master_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.no3T_subset_compl_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.smallT_refute' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.smallT_extremal_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.largeT_cpw_bound_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_le_of_woodall' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c2kfree_strongClique_stability_of_woodall' depends on axioms: [propext, Classical.choice, Quot.sound]
'KGLow.c8free_n_le_15_edges_le_75' depends on axioms: [propext, Classical.choice, Quot.sound]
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

---

## 3. Elaborated Headline Statements

```lean
KGLow.threshR1 : ℕ → ℕ
@KGLow.woodall_thm4_cycles : ∀ {W : Type u_1} [inst : Fintype W] [DecidableEq W] (F : SimpleGraph W)
  [inst_2 : DecidableRel F.Adj],
  3 ≤ Fintype.card W →
    Fintype.card W * Fintype.card W / 4 < F.edgeFinset.card →
      ∀ {ℓ : ℕ}, 3 ≤ ℓ → ℓ ≤ (Fintype.card W + 3) / 2 → ∃ u p, p.IsCycle ∧ p.length = ℓ
@KGLow.woodall_thm4_c2kfree : ∀ {k : ℕ},
  3 ≤ k →
    ∀ {W : Type u_1} [inst : Fintype W] [DecidableEq W] (F : SimpleGraph W) [inst_2 : DecidableRel F.Adj],
      4 * k - 3 ≤ Fintype.card W →
        (¬∃ u p, p.IsCycle ∧ p.length = 2 * k) → F.edgeFinset.card ≤ Fintype.card W * Fintype.card W / 4
@KGLow.c2kfree_strongClique_le : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj]
  {k Δ : ℕ},
  3 ≤ k →
    KGLow.threshR1 k ≤ Δ →
      G.maxDegree ≤ Δ →
        (¬∃ u p, p.IsCycle ∧ p.length = 2 * k) →
          ∀ (C : Finset (Sym2 V)),
            (∀ e ∈ C, e ∈ G.edgeSet) →
              (∀ e₁ ∈ C,
                  ∀ e₂ ∈ C,
                    ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
                C.card ≤ (2 * k - 1) * (Δ - k + 1)
@KGLow.c2kfree_strongClique_le_4k_sub_2 : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj] {k Δ : ℕ},
  3 ≤ k →
    k ≤ 9 →
      4 * k - 2 ≤ Δ →
        G.maxDegree ≤ Δ →
          (¬∃ u p, p.IsCycle ∧ p.length = 2 * k) →
            ∀ (C : Finset (Sym2 V)),
              (∀ e ∈ C, e ∈ G.edgeSet) →
                (∀ e₁ ∈ C,
                    ∀ e₂ ∈ C,
                      ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
                  C.card ≤ (2 * k - 1) * (Δ - k + 1)
@KGLow.c2kfree_strongClique_le_max_form : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj] {k Δ : ℕ},
  3 ≤ k →
    max (4 * k - 2) (22 * k / 5 - 4) ≤ Δ →
      G.maxDegree ≤ Δ →
        (¬∃ u p, p.IsCycle ∧ p.length = 2 * k) →
          ∀ (C : Finset (Sym2 V)),
            (∀ e ∈ C, e ∈ G.edgeSet) →
              (∀ e₁ ∈ C,
                  ∀ e₂ ∈ C,
                    ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
                C.card ≤ (2 * k - 1) * (Δ - k + 1)
@KGLow.c2kfree_strongClique_le_maxDegree : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj] {k : ℕ},
  3 ≤ k →
    KGLow.threshR1 k ≤ G.maxDegree →
      (¬∃ u p, p.IsCycle ∧ p.length = 2 * k) →
        ∀ (C : Finset (Sym2 V)),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C,
                ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card ≤ (2 * k - 1) * (G.maxDegree - k + 1)
@KGLow.c2kfree_strongClique_le_fin : ∀ {N k Δ : ℕ} (G : SimpleGraph (Fin N)) [inst : DecidableRel G.Adj],
  3 ≤ k →
    KGLow.threshR1 k ≤ Δ →
      G.maxDegree ≤ Δ →
        (¬∃ u p, p.IsCycle ∧ p.length = 2 * k) →
          ∀ (C : Finset (Sym2 (Fin N))),
            (∀ e ∈ C, e ∈ G.edgeSet) →
              (∀ e₁ ∈ C,
                  ∀ e₂ ∈ C,
                    ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
                C.card ≤ (2 * k - 1) * (Δ - k + 1)
@KGLow.c8free_strongClique_le_d14 : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj] {Δ : ℕ},
  14 ≤ Δ →
    G.maxDegree ≤ Δ →
      (¬∃ u p, p.IsCycle ∧ p.length = 8) →
        ∀ (C : Finset (Sym2 V)),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C,
                ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card ≤ 7 * (Δ - 3)
@KGLow.c2kfree_strongClique_stability : ∀ {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj] {k Δ : ℕ},
  3 ≤ k →
    KGLow.threshR1 k + 1 ≤ Δ →
      G.maxDegree ≤ Δ →
        (¬∃ u p, p.IsCycle ∧ p.length = 2 * k) →
          ∀ (C : Finset (Sym2 V)),
            (∀ e ∈ C, e ∈ G.edgeSet) →
              (∀ e₁ ∈ C,
                  ∀ e₂ ∈ C,
                    ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
                (2 * k - 2) * Δ - (2 * k - 1) * (k - 1) + (KGLow.threshR1 k + 1) ≤ C.card →
                  ∃ U,
                    U.card = 2 * k - 1 ∧
                      (∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) ∧
                        (∀ e ∈ C, ∃ u ∈ U, u ∈ e) ∧
                          (∀ w ∉ U, {u ∈ U | G.Adj u w}.card ≤ 1) ∧
                            ∀ u ∈ U, {w | w ∉ U ∧ s(u, w) ∈ C}.card ≤ Δ - (2 * k - 2)
@KGLow.c2kfree_strongClique_unique_extremal : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj] {k Δ : ℕ},
  3 ≤ k →
    KGLow.threshR1 k + 1 ≤ Δ →
      G.maxDegree ≤ Δ →
        (¬∃ u p, p.IsCycle ∧ p.length = 2 * k) →
          ∀ (C : Finset (Sym2 V)),
            (∀ e ∈ C, e ∈ G.edgeSet) →
              (∀ e₁ ∈ C,
                  ∀ e₂ ∈ C,
                    ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
                C.card = (2 * k - 1) * (Δ - k + 1) →
                  Nonempty
                    (SimpleGraph.induce {v | ∃ w, s(v, w) ∈ C} (SimpleGraph.fromEdgeSet ↑C) ≃g KGLow.hairyKDelta k Δ)
@KGLow.c8free_strongClique_unique_d15 : ∀ {V : Type u_1} [inst : Fintype V] (G : SimpleGraph V)
  [inst_1 : DecidableRel G.Adj] {Δ : ℕ},
  15 ≤ Δ →
    G.maxDegree ≤ Δ →
      (¬∃ u p, p.IsCycle ∧ p.length = 8) →
        ∀ (C : Finset (Sym2 V)),
          (∀ e ∈ C, e ∈ G.edgeSet) →
            (∀ e₁ ∈ C,
                ∀ e₂ ∈ C, ∀ (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet), G.lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) →
              C.card = 7 * (Δ - 3) →
                Nonempty
                  (SimpleGraph.induce {v | ∃ w, s(v, w) ∈ C} (SimpleGraph.fromEdgeSet ↑C) ≃g KGLow.hairyKDelta 4 Δ)
```

---

## 4. Hygiene Grep & Gates `V3`–`V6` Verification

- **Hygiene Grep (`rg -n` across `/workspace/research/STRC6/kglow/src/KGLow/`):**
  Scanned `\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|unsafe|partial|implemented_by|extern|csimp|opaque|debug|ring|linarith|nlinarith|push_cast|interval_cases)\b|Finset\.[Ss]ort\b|Mathlib\.Tactic|^\s*set_option\b|^\s*local\s+instance\b|^\s*import\s+Mathlib$|#eval` -> only line 7 docstring comment in `Staircase_Expand.lean` (`avoiding \`Finset.Sort\``); Gate `V3` comment-stripped regex scan returned **0 violations**.
- **Gate `V3` (LOC, `E1` Purity, Cleanliness, Immutable Checksums):**
  - `40/40` `KGLow` source files `≤ 395` LOC (`max = 391` LOC).
  - Zero `open scoped Classical` outside `section ClassicalBridge` in `K4_KST_N15.lean` (`No3T_Accounting` and `CliquePaddedWoodall` also isolate internal classical proofs in `section ClassicalBridge`); zero `[DecidableEq V]` on non-stability public signatures.
  - Zero `.olean`, `.ir`, or `.setup.json` artifacts anywhere under `/workspace/research/STRC6/kglow/`.
  - Immutable `kgen` (`33/33` in `HASHES.sha256`) and immutable specs (`KGLOW.md`, `PROOF_R1.md`, `PLAN_KGL.md`, `CRITIQUE_KGL.md`, `PLAN_KGL_ERRATA.md`) verified unchanged.
- **Gate `V4` (`tools/check_port_diff.py`):**
  - `Sanity_HairyK`: `261` non-blank lines match `KGen.Sanity_HairyK` byte-for-byte.
  - `Stability_Parametric`: `95` non-blank lines match `KGen.Stability` byte-for-byte.
  - `StabilityUnique_Iso`: `178` non-blank lines match `KGen.StabilityUnique` byte-for-byte.
  - `StabilityUnique`: `18` non-blank lines match `KGen.StabilityUnique` byte-for-byte.
- **Gate `V5` (`audit/AuditTypes.lean`):** Pure-Mathlib signatures verified cleanly without `open scoped Classical`.
- **Gate `V6` (`T1`–`T6`):**
  - `T1`: `C.card ≤ (2 * k - 1) * (Δ - k + 1) - 1` rejected by kernel AND refuted by `hairyKDelta_sharp 3 10`.
  - `T2`: weakened threshold `f(k) - 1` (and `13 ≤ Δ` for `k = 4`) rejected with `Type mismatch` across all `13` threshold-referencing modules (`Main`, `Main_Parametric`, `K4_KST_N15`, `Staircase_Arith`, `Staircase_Ham`, `Staircase_Case2Lower`, `Staircase_Case2a`, `Staircase_Case2b`, `Staircase_Case2`, `Staircase_Refute`, `Sanity_HairyK`, `Stability_Parametric`, `StabilityUnique`).
  - `T3`: dropped `hC2k` rejected AND `(⊤ : SimpleGraph (Fin 11))` violates `≤ 40` (`55 > 40`, `maxDegree ≤ 10`).
  - `T4`: tampered `(hairyKDelta 3 10).edgeFinset.card = 41` rejected by kernel.
  - `T5`: injected `sorry` in temp copies of `Staircase_Refute` and `K4_P7Free` caught by hygiene scan and `#print axioms` (`sorryAx`), with all `Woodall_*.olean` removed before compiling `K4_KST_N15` (confirming `c8free_strongClique_le_d14` has zero Woodall dependency).
  - `T6`: unauthorized edits in temp copies of `Sanity_HairyK` and `StabilityUnique_Iso` rejected by `check_port_diff.py`.

---

## 5. Module Splits & Errata Applied (`E1`–`E9`, `F1`)

- **Woodall (`#1`–`#5`):** Split cleanly into `15` pure-Mathlib modules (`Woodall_List`, `Woodall_BondyPred`, `Woodall_Bondy`, `Woodall_Path`, `Woodall_Gaps`, `Woodall_ExtDeg`, `Woodall_WeakPancyclic`, `Woodall_OpenSeg`, `Woodall_VineCore`, `Woodall_VineExist`, `Woodall_VineMin`, `Woodall_VineAlt`, `Woodall_Vine`, `Woodall_Dirac`, `Woodall_Thm4`), peak `924.3 MiB`.
- **`E1`–`E8` & `F1` Splits:**
  - `No3T_Accounting` split into `No3T_Compl` + `No3T_Accounting` (**E6** public `card_edgeFinset_add_inducedEdges_le_delGraph`).
  - `Staircase_Realize` split into `Staircase_Expand` + `Staircase_Realize`.
  - `Staircase_Refute` split per `F1`/`E8` into `Staircase_Ham`, `Staircase_Case2Lower`, `Staircase_Case2a`, `Staircase_Case2b`, `Staircase_Case2` (elaboration-reduced without `simpa`/`omega` overhead -> `796.2 MiB`), and `Staircase_Refute`.
  - `CliquePaddedWoodall` split into `CliquePaddedWoodall_Core` (**E4** `WoodallThm4Prop k` on `Fin n`) + `CliquePaddedWoodall`.
  - `k = 4` `P_7`-free / KST split into `K4_PathSplit` + `K4_PathFree` + `K4_P7Free` + `K4_KST_N15` (**E2** `Wall 1` covering `T ∈ {3..7}` with slack `T * (Δ - 14)`). Renamed `K4_PathSplit.IsPathList` / `isPathList_reverse` -> `IsSimplePathList` / `isSimplePathList_reverse` so importing both `KGLow.Woodall_Thm4` and `KGLow.K4_KST_N15` in `KGLow.Main` has zero symbol collision.
  - **E5:** Split `StabilityUnique` into `StabilityUnique_Iso` + `StabilityUnique`; factored shared `private lemma boundary_witness` in `Sanity_HairyK` (`rfl` numerals avoiding kernel `Fin 255`/`Fin 437` expansion).

Status: READY FOR VERIFY
