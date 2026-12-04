# LD7 Build Report — Theorem 1D (`k = 3`, `Δ ≥ 7`, `ω'₂(G) ≤ 5Δ - 10`)

## 1. Environment & Toolchain

- Lean toolchain: `/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean` (`Lean v4.33.1`)
- Resource-bounded compiler wrapper: `/workspace/research/STRC6/run_low_lean_candidate_v3.sh 600 <lean> -j1 -M 3000 -s 65536`
- Read-only upstream `.olean` dependencies loaded via `LEAN_PATH`:
  `/tmp/mlp.txt` (Mathlib / Batteries), `/tmp/cckp43` (`CCKP43`), `/tmp/ld3` (`LD3`), `/tmp/ld10` (`LD10`), `/tmp/ld8` (`LD8`)
- Target build directory: `/tmp/ld7` (zero `.olean` files inside `/workspace/research/STRC6/ld7`)

## 2. Spec Integrity & Read-Only Upstream Verification

- `PROOF_1D_D7.md`, `PLAN_1D.md`, and `CRITIQUE_1D.md` verified byte-for-byte unmodified against `*.sha256`.
- Zero edits to `CCKP43`, `LD3`, `LD10`, `LD8`, or any upstream `.olean`.

## 3. Module Inventory & `<= 420` LOC Compliance (`MAJOR-1`)

All 36 modules in `/workspace/research/STRC6/ld7/src/LD7/` (10,452 total LOC; max single file = `CaseU2_Helpers_D7.lean` at `401` LOC) compile strictly one at a time under `run_low_lean_candidate_v3.sh`. All upfront and local splits are documented in `/workspace/research/STRC6/ld7/BUILD_PROGRESS.md` with zero deletions outside `/tmp/ld7`:

| # | Module (`LD7.*`) | Barrier / Role | LOC |
|---|---|---|---|
| 1 | `Common2K2` | Barrier 1 (`|U|=5`): `2K2₇` trigger | 188 |
| 2 | `CaseU5_N43_D7` | Barrier 1 (`|U|=5`): `N(c) ∈ {3, 4}` algebraic | 376 |
| 3 | `CaseU5_N3_D7` | Barrier 1 (`|U|=5`): `N(c) = 3` leaf/non-leaf | 299 |
| 4 | `CaseU5_N2_Ord2_D7` | Barrier 1 (`|U|=5`): `N(c) = 2` order-2 pair | 364 |
| 5 | `CaseU5_N2_Ord3_D7` | Barrier 1 (`|U|=5`): `N(c) = 2` order-3 local split | 329 |
| 6 | `CaseU5_D7` | Barrier 1 (`|U|=5`): `case_U_eq_5_d7_of_del0`, `case_U_eq_5_d7`, `IsExtR3Free`, `extR3_forbidden_d7` | 234 |
| 7 | `ExtR3_Conn` | Barrier 2 (`ExtR3`): vertex cover / connectivity helpers | 323 |
| 8 | `ExtR3_Nbhd` | Barrier 2 (`ExtR3`): neighborhood edge bounds (`≤ 6` / `K₃⊔K₃`) | 353 |
| 9 | `ExtR3_Tools` | Barrier 2 (`ExtR3`): `c6free_extR3_card_edges_le_h7` & `h7` bounds | 282 |
| 10 | `CaseU1_D7` | Barrier 2 (`|U|≤1`): 4-vertex ≤ 3 edges & `|U|=1` helpers | 339 |
| 11 | `CaseU0_Helpers_D7` | Barrier 2 (`|U|≤1`): local split of `|U|=0` `ExtR3` component merge | 387 |
| 12 | `CaseU0_D7` | Barrier 2 (`|U|≤1`): `case_U_le_1_d7` | 299 |
| 13 | `CaseU2_Helpers_D7` | Barrier 3 (`|U|=2`): 7-vertex degree/neighbor helpers | 401 |
| 14 | `CaseU2_K4K4` | Barrier 3 (`|U|=2`): `IsK4DotK4` characterization (`≤ 7` verts, `≥ 12` edges) | 267 |
| 15 | `CaseU2_Comp_D7` | Barrier 3 (`|U|=2`): local split for `≤ 7` component extraction | 344 |
| 16 | `CaseU2_D7` | Barrier 3 (`|U|=2`): `case_U_eq_2_d7` | 330 |
| 17 | `CaseU3_K3_D7` | Barrier 4 (`|U|=3`): `H-U` `K₃` contradiction | 151 |
| 18 | `CaseU3_K4P_D7` | Barrier 4 (`|U|=3`): `K₄ + pendant` 5-vertex component refutation | 308 |
| 19 | `CaseU3_TriFree_Comp_D7` | Barrier 4 (`|U|=3`): local split for triangle-free component extraction | 347 |
| 20 | `CaseU3_TriFree_D7` | Barrier 4 (`|U|=3`): `u3_c5_contra_d7` & `u3_trifree_d7` | 260 |
| 21 | `CaseU3_D7` | Barrier 4 (`|U|=3`): `u3_k2_join_3k1_d7`, `case_U_eq_3_d7` | 142 |
| 22 | `CaseU4_P3_Rules` | Barrier 5 (`|U|=4`): `U4P3Ctx` & Rules M1–M3, P1–P6 | 395 |
| 23 | `CaseU4_Classify` | Barrier 5 (`|U|=4`): `FourVertClass` & `classify_four_vert_le4` | 390 |
| 24 | `CaseU4_Helpers_D7` | Barrier 5 (`|U|=4`): local split of shared `C₆`/`C₀`-disjointness helpers | 301 |
| 25 | `CaseU4_4K1_D7` | Barrier 5 (`|U|=4`): `u4_4k1_p3_d7`, `u4_4k1_eC0_le1_d7` | 313 |
| 26 | `CaseU4_K2_D7` | Barrier 5 (`|U|=4`): `u4_eC0_le1_d7` (all 9 `FourVertClass` branches, `eC₀ ≤ 1`) | 283 |
| 27 | `CaseU4_P3_Sparse` | Barrier 5 (`|U|=4`): `u4_p3_2k2_d7`, `u4_p3_p3_k1_d7`, `u4_p3_p4_d7` | 347 |
| 28 | `CaseU4_P3_Dense` | Barrier 5 (`|U|=4`): `u4_p3_k3_k1_d7`, `u4_p3_k13_d7`, `u4_p3_c4_d7`, `u4_p3_paw_d7` | 225 |
| 29 | `CaseU4_P3_K2_Helpers_D7` | Barrier 5 (`|U|=4`): `K₂+2K₁` edge/triple `C₆` & `|H|=1`/`ex=3` helpers | 222 |
| 30 | `CaseU4_P3_K2_Mid_D7` | Barrier 5 (`|U|=4`): `k2_cx_a3_ex_a2_kill`, `k2_ge2_cx_le2`, `k2_ex_c3_ge2_kill` | 315 |
| 31 | `CaseU4_P3_K2_2K1` | Barrier 5 (`|U|=4`): `u4_p3_k2_2k1_d7` | 333 |
| 32 | `CaseU4_P3_D7` | Barrier 5 (`|U|=4`): `case_U_eq_4_eC0_le_two_d7` (`compHalfSum = 0`, `eC₀ ≤ 1`, `eC₀ = 2`) | 196 |
| 33 | `CaseU4_D7` | Barrier 5 (`|U|=4`): `case_U_eq_4_d7` (`8 ≤ Δ`, `K₃`, non-`K₃`) | 37 |
| 34 | `Main` | Theorem 1D (`c6free_strongClique_le_d7`, `_maxDegree_d7`, `_fin_d7`) | 98 |
| 35 | `Sanity` | S1–S4 sharpness & non-vacuity checks (`7 ≤ Δ`, `Fin 20`, `Fin 25`, `Fin 0`, `Fin 6`) | 391 |
| 36 | `Sanity_K4K4` | S5 `K₄·K₄` `Fin 7` witness (`k4dotK4_nonvacuity_d7`) | 283 |

## 4. Critique Compliance (`CRITIQUE_1D.md`)

- `MAJOR-1`: Module DAG split upfront and extended with strictly bounded local splits (`ExtR3_*`, `CaseU5_N2_Ord2/3_D7`, `CaseU0_Helpers_D7`, `CaseU2_Helpers/Comp_D7`, `CaseU3_TriFree_Comp_D7`, `CaseU4_Helpers_D7`, `CaseU4_P3_K2_Helpers/Mid_D7`); `CaseU4_P3_D7` does not import `LD10.CaseU4_K3` or `LD8.CaseU4_D8`.
- `MAJOR-2`: `U4P3Ctx` has complete fields (`rxC₀`, `hrx_le`, `hcx_le`, `h_acct`, `h_ex_sum`, `hI₀`, `hdisj_UC`, `hpqH`, `hqrH`).
- `MINOR-1`: `u4_p3_rule_P3` proved in subtraction-free form (`2 + |N_q ∩ U| + |H_u ∩ I₀| ≤ 8`); `u4_p3_rule_P1`/`P2`/`P5` proved cleanly.
- `MINOR-2`: Upstream `LD8.ExtR3` `c6free_nr_disjoint_of_ge3_ge2`, `4 * f a ≤ 15` (`N4`), and `(r_i, c, a, b)` (`Ord2`) conventions respected.
- `MINOR-3`: `case_U_eq_{2..5}_d7` accept `hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5` directly; `Main.lean` dispatches uniformly.
- `MINOR-4`: `ld7/replay.sh` verifies sentinel `.olean`s (`CCKP43`, `LD3`, `LD10`, `LD8`), enforces empty `OUT` (`/tmp/ld7`) before building, and verifies pre/post source hashes against `HASHES.sha256`.

## 5. Axiom & Hygiene Checks

Output from clean cold replay (`/workspace/research/STRC6/ld7/replay.sh`) into empty `/tmp/ld7` (2m40.293s real):

- `LD7.c6free_strongClique_le_d7`: `[propext, Classical.choice, Quot.sound]`
- `LD7.c6free_strongClique_le_maxDegree_d7`: `[propext, Classical.choice, Quot.sound]`
- `LD7.c6free_strongClique_le_fin_d7`: `[propext, Classical.choice, Quot.sound]`
- `LD7.hairyK5Delta_d7`: `[propext, Classical.choice, Quot.sound]`
- `LD7.hairyK5Delta7_concrete`: `[propext, Classical.choice, Quot.sound]`
- `LD7.hairyK5Delta8_concrete`: `[propext, Classical.choice, Quot.sound]`
- `LD7.empty_graph_nonvacuity_d7`: `[propext, Classical.choice, Quot.sound]`
- `LD7.f1Witness6_d7`: `[propext, Classical.choice, Quot.sound]`
- `LD7.extR3_forbidden_nonvacuity_d7`: `[propext, Classical.choice, Quot.sound]`
- `LD7.k4dotK4_nonvacuity_d7`: `[propext, Classical.choice, Quot.sound]`

Static hygiene audit across `/workspace/research/STRC6/ld7/src/`:
- Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `partial`, `set_option`, `interval_cases`, `ofReduceBool`, `trustCompiler`, `local instance`, `attribute [instance]`, `import Mathlib`, `Mathlib.Tactic`, `#eval`, `#reduce`): `0` matches (`rg` exit code `1`).
- `#print` directives occur strictly inside `Main.lean`, `Sanity.lean`, and `Sanity_K4K4.lean`.
- Pre/post `.lean` checksums (`ld7/HASHES.sha256`, 36 entries) match identically; built `.olean` checksums recorded in `ld7/OLEAN_HASHES_build.sha256` (36 entries).
- Re-running `ld7/replay.sh` with non-empty `/tmp/ld7` fails immediately as required (`ERROR: /tmp/ld7 must be absent or empty before cold replay`).

Status: READY FOR VERIFY
