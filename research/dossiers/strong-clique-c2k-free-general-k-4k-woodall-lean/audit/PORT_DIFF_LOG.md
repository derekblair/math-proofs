# Port Diff Log (`STRC6/kglow/PORT_DIFF_LOG.md`)

All frozen upstream `KGen` sources under `/workspace/research/STRC6/kgen/` (33 `.lean` files) remain strictly read-only and unmodified (verified via `cd /workspace/research/STRC6/kgen && sha256sum -c HASHES.sha256`). Twelve legacy `KGen` modules (`LargeD_Step3`, `SmallD_*`, `Main`, `Sanity_HairyK`, `Stability`, `StabilityUnique`) are superseded by `KGLow` modules and never compiled or imported into `KGLow`.

## Allowed Diff Taxonomy (`PLAN_KGL.md` §3 + `PLAN_KGL_ERRATA.md` E1, E5)

- `D-MOD`: Update `module` / `public import` headers from `KGen.{Main,Sanity_HairyK,Stability,StabilityUnique}` to `KGLow.{Main_Parametric,K4_KST_N15,Main,Sanity_HairyK,Stability_Parametric,StabilityUnique_Iso}`.
- `D-NS`: Rename `namespace KGen` -> `namespace KGLow` (and restore explicit `KGen.CCKP43M.` qualifier where `open SimpleGraph` replaces `open SimpleGraph KGen`).
- `D-THRESH`: Lower threshold `5 * k - 2` / `5 * k - 1` -> `threshR1 k` / `threshR1 k + 1` (using `four_mul_sub_two_le_threshR1`), replace `largeD_bound_slack` -> `largeT_cpw_bound_slack` / `largeT_k4_bound_slack`, replace `smallD_extremal_structure` -> `smallT_extremal_structure`, generalize `hΔ` in `iso_hairyKDelta_of_structure` from `5 * k - 1 ≤ Δ` to `2 * k - 1 ≤ Δ`, update boundary witnesses to `(3, 10)`, `(4, 14)`, `(8, 30)`, `(9, 34)`, `(10, 40)`, and factor shared `boundary_witness` / `extremal_structure_from_stability`.
- `D-SPLIT` (**E5**): Split `StabilityUnique` into `KGLow.StabilityUnique_Iso` (`iso_hairyKDelta_of_structure`) and `KGLow.StabilityUnique` (`c2kfree_strongClique_stability`, `c2kfree_strongClique_unique_extremal`, `c2kfree_strongClique_unique_4k_sub_1`, `c8free_strongClique_unique_d15`) so every file stays `≤ 395` LOC (`≤ 367` LOC achieved).
- `D-VIS`: Promote `private lemma iso_hairyKDelta_of_structure` -> `theorem iso_hairyKDelta_of_structure` across the **E5** split boundary so `KGLow.StabilityUnique` consumes it.

## Per-File Port Mapping Table

| Frozen `KGen` Source (LOC) | `KGLow` Module (LOC) | Verbatim Core Blocks Preserved Byte-Identical | Allowed Diff Tags |
|---|---:|---|---|
| `kgen/src/KGen/Sanity_HairyK.lean` (`346`) | `KGLow/Sanity_HairyK.lean` (`367`) | `hairyKDeltaAdj`, `hairyKDelta`, `hairyKDelta_sharp` (`KGen` L19–L292, `274` lines) byte-identical modulo `D-NS` (`KGen.CCKP43M`) | `D-MOD`, `D-NS`, `D-THRESH` (`hairyKDelta_attains_theoremR1`, shared `boundary_witness`, 5 R1 witnesses, `empty_graph_nonvacuity`) |
| `kgen/src/KGen/Stability.lean` (`224`) | `KGLow/Stability_Parametric.lean` (`285`) | `list_isChain_of_nodup_clique`, `list_append_singleton_getLast`, `stability_nbrs_bound`, `stability_non_core_deg_le_one` (`KGen` L32–L53 & L67–L162) byte-identical | `D-MOD`, `D-NS`, `D-THRESH` (`WoodallThm4Prop k` parametric `c2kfree_strongClique_stability_of_woodall` + unconditional `c8free_strongClique_stability_d15` sharing `stability_of_smallT`) |
| `kgen/src/KGen/StabilityUnique.lean` (`369`) | `KGLow/StabilityUnique_Iso.lean` (`210`) | `hairyKDelta_adj_iff'` (`KGen` L36–L44) and `iso_hairyKDelta_of_structure` (`KGen` L166–L343, `178` lines) byte-identical modulo `D-VIS` and `D-THRESH` (`hΔ : 2 * k - 1 ≤ Δ`) | `D-MOD`, `D-NS`, `D-SPLIT` (**E5**), `D-VIS`, `D-THRESH` |
| *(same)* | `KGLow/StabilityUnique.lean` (`251`) | `card_top_edgeFinset_coe` (`KGen` L46–L64) byte-identical | `D-MOD`, `D-NS`, `D-SPLIT` (**E5**), `D-THRESH` (discharges `WoodallThm4Prop k` unconditionally + `unique_4k_sub_1` + `c8free_strongClique_unique_d15`, zero `[DecidableEq V]` on uniqueness headlines) |
