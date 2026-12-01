# Port Diff Log (`STRC6/k4d13/PORT_DIFF_LOG.md`)

All frozen upstream `KGen` sources under `/workspace/research/STRC6/kgen/` (`33` `.lean` files) and `KGLow` sources under `/workspace/research/STRC6/kglow/` (`40` `.lean` files) remain strictly read-only and unmodified (verified via `sha256sum -c HASHES.sha256` in both packages). Twenty-one `KGen` modules and thirty-eight `KGLow` modules are compiled from unmodified upstream sources into `/tmp/K4D13/{kgen_olean,kglow_olean}` and verified bit-for-bit against `kglow/OLEAN_HASHES_build.sha256` by normalized module path (`E7`).

Only **one** upstream module is adapted as a new versioned file inside `K4D13`: `K4D13.Staircase_Realize_Low` (`PLAN_K4D13.md` §3.2, `PLAN_K4D13_ERRATA.md` E1 & E4).

## Allowed Diff Taxonomy (`PLAN_K4D13_ERRATA.md` E1, E4)

- `D-MOD`: Add `public import KGLow.Staircase_Realize` so `KGLow.IsStaircaseValid` is reused without redefinition.
- `D-NS`: Change `namespace KGLow` / `end KGLow` to `namespace K4D13` / `end K4D13`, and `open SimpleGraph KGen` to `open SimpleGraph KGen KGLow` so `IsStaircaseValid`, `scoreF`, `edgeWeight`, `sortRel*`, `card_extNbrs_add_scoreF_eq`, `common_neighbors_ge_of_nonadj_sharp`, and `c2k_of_simpleCycle_2k_list` resolve unqualified.
- `D-DEDUP`: Drop `def IsStaircaseValid` (lines 19–21 of `KGLow/Staircase_Realize.lean`), reusing `KGLow.IsStaircaseValid`.
- `D-NAME`: Rename `theorem c2k_of_staircase_simpleCycle_2k` to `theorem c2k_of_staircase_simpleCycle_2k_low`.
- `D-THRESH` (**E1**): Weaken `(hΔ : 4 * k - 2 ≤ Δ)` on line 48 to `(hΔ : 2 * k ≤ Δ)` (`8 ≤ Δ` at `k = 4`), avoiding `ℕ`-subtraction underflow in `KGLow.IsStaircaseValid`'s `Δ - 2 * k + 2`.

## Per-File Port Mapping Table

| Frozen `KGLow` Source (LOC) | `K4D13` Module (LOC) | Verbatim Core Blocks Preserved Byte-Identical | Allowed Diff Tags |
|---|---:|---|---|
| `kglow/src/KGLow/Staircase_Realize.lean` (`190`) | `K4D13/Staircase_Realize_Low.lean` (`188`) | `succMod_inj`, `disjoint_extNbrs_U` (`KGLow` L23–L42) and the entire proof body (`KGLow` L55–L188) byte-identical | `D-MOD`, `D-NS`, `D-DEDUP`, `D-NAME`, `D-THRESH` (**E1**) |
