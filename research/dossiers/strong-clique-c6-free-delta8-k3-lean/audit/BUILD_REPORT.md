# LD8 Build Report — Theorem 1C (`k = 3`, `8 ≤ Δ`, `|C| ≤ 5Δ - 10`)

## 1. Summary

Package `LD8` formalizes Theorem 1C (`k = 3`, `8 ≤ Δ`, `C.card ≤ 5 * Δ - 10` for `C₆`-free finite simple graphs) on top of verified read-only packages `CCKP43`, `LD3`, and `LD10`, following `PROOF_1C_D8.md`, `PLAN_1C.md`, and the fixes requested in `CRITIQUE_1C.md` §8 (MAJOR-1–3 and MINOR-3–4 as listed below; MINOR-1 and MINOR-2 corrected in `proof/PROOF_1C_D8.md` in this commit):

- **`MAJOR-1` (Module Splitting & Memory Discipline):** All `20` Lean modules in `src/LD8/*.lean` have `≤ 421` LOC (`6406` total LOC). `CaseU4_Tools_D8`, `CaseU4_Cases_D8`, `CaseU4_K2_2K1_D8`, and `CaseU4_Algebra_D8` do not import `LD10.CaseU4_K3`; `CaseU4_D8` alone imports `LD10.CaseU4_K3` to dispatch `K₃` to `LD10.case_U_eq_4_k3_killer (by omega : 7 ≤ Δ)`. `P5Free` (`562` LOC originally) was split into `P5FreeConn.lean` (`377` LOC) and `P5Free.lean` (`197` LOC).
- **`MAJOR-2`:** No `Finset.card_eq_five`; `IsK4Pendant` and `IsK2Join3K1` require `edgeFinset.card = 7`.
- **`MAJOR-3`:** `extR3_F1_nonvacuity` on `f1Witness6 : SimpleGraph (Fin 6)` runs cleanly inside `section ClassicalSanity; open scoped Classical` without `DecidableRel` diamonds, proving `f1C₀.card = 5`, `f1C₀ = Finset.univ.filter (fun x : Fin 6 => x.1 < 5)`, `ContainsF1`, `ExtR3Props`, `IsC6Free`, and `f1Witness6Edges.card ≤ 5 * 8 - 10` via `case_U_eq_5_d8_of_del0`.
- **`MINOR-3` / `MINOR-4`:** Direct `neighborFinset` typing in `c6free_neighbor_p5free`, addition form `c6free_R_card_one_p3free`, direct walk induction in `P5FreeConn`, and `#print axioms` inside `Main.lean` and `Sanity.lean`.

## 2. Module Inventory & Cold Clean Replay

Executed `rm -rf /tmp/ld8 && /workspace/research/STRC6/ld8/replay.sh` (`need=600` via `/workspace/research/STRC6/run_low_lean_candidate_v3.sh`, Lean `v4.33.1`, `-j1 -M 3000 -s 65536`, `LEAN_PATH="$(cat /tmp/mlp.txt):/tmp/cckp43:/tmp/ld3:/tmp/ld10:/tmp/ld8"`). Result: `rc=0`, `0` errors, `0` warnings, `REPLAY OK: 20 modules built cleanly into /tmp/ld8/LD8`.

| # | Module (`LD8.*`) | LOC | Replay Wall | Output `.olean` (`/tmp/ld8/LD8/`) |
|---:|---|---:|---:|---|
| 1 | `CommonP3u` | 122 | 3s | `CommonP3u.olean` (471,048 B) |
| 2 | `P5FreeConn` | 377 | 4s | `P5FreeConn.olean` (1,246,336 B) |
| 3 | `P5Free` | 197 | 2s | `P5Free.olean` (715,272 B) |
| 4 | `CaseU_Le2_Tools` | 416 | 3s | `CaseU_Le2_Tools.olean` (1,158,984 B) |
| 5 | `CaseU_Le2_D8` | 318 | 5s | `CaseU_Le2_D8.olean` (2,247,752 B) |
| 6 | `CaseU5_SumExact` | 399 | 4s | `CaseU5_SumExact.olean` (1,736,824 B) |
| 7 | `CaseU5_N43` | 287 | 11s | `CaseU5_N43.olean` (2,225,656 B) |
| 8 | `CaseU5_N2` | 418 | 11s | `CaseU5_N2.olean` (2,096,960 B) |
| 9 | `CaseU5_D8` | 229 | 4s | `CaseU5_D8.olean` (1,945,616 B) |
| 10 | `ExtR3` | 402 | 3s | `ExtR3.olean` (1,164,416 B) |
| 11 | `FiveVertGe7` | 421 | 4s | `FiveVertGe7.olean` (1,286,240 B) |
| 12 | `CaseU3_Tools` | 328 | 5s | `CaseU3_Tools.olean` (1,332,680 B) |
| 13 | `CaseU3_D8` | 398 | 13s | `CaseU3_D8.olean` (1,861,184 B) |
| 14 | `CaseU4_Tools_D8` | 415 | 4s | `CaseU4_Tools_D8.olean` (1,319,440 B) |
| 15 | `CaseU4_Cases_D8` | 389 | 5s | `CaseU4_Cases_D8.olean` (2,232,152 B) |
| 16 | `CaseU4_K2_2K1_D8` | 362 | 11s | `CaseU4_K2_2K1_D8.olean` (4,437,712 B) |
| 17 | `CaseU4_Algebra_D8` | 421 | 14s | `CaseU4_Algebra_D8.olean` (4,474,328 B) |
| 18 | `CaseU4_D8` | 37 | 2s | `CaseU4_D8.olean` (260,072 B) |
| 19 | `Main` | 96 | 2s | `Main.olean` (180,960 B) |
| 20 | `Sanity` | 374 | 4s | `Sanity.olean` (1,517,464 B) |
| **Total** | **20 modules** | **6406** | — | **20 `.olean` files** |

## 3. Public Headline Statements & Axiom Audit

All audited declarations depend exclusively on `[propext, Classical.choice, Quot.sound]`:

- `LD8.c6free_strongClique_le_d8` (`8 ≤ Δ`, `G.maxDegree ≤ Δ`, `C₆`-free `G` -> `C.card ≤ 5 * Δ - 10`): `[propext, Classical.choice, Quot.sound]`
- `LD8.c6free_strongClique_le_maxDegree_d8` (`8 ≤ G.maxDegree` -> `C.card ≤ 5 * G.maxDegree - 10`): `[propext, Classical.choice, Quot.sound]`
- `LD8.c6free_strongClique_le_fin_d8` (`Fin N` specialization): `[propext, Classical.choice, Quot.sound]`
- `LD8.hairyK5Delta_sharp` (`∀ Δ, 8 ≤ Δ`, `maxDegree = Δ`, `C₆`-free, strong clique of size `5 * Δ - 10`): `[propext, Classical.choice, Quot.sound]`
- `LD8.hairyK5Delta8_concrete` (`Fin 25`, `maxDegree = 8`, `|C| = 30`): `[propext, Classical.choice, Quot.sound]`
- `LD8.hairyK5Delta9_concrete` (`Fin 30`, `maxDegree = 9`, `|C| = 35`): `[propext, Classical.choice, Quot.sound]`
- `LD8.empty_graph_nonvacuity_d8` (`Fin 0` empty graph): `[propext, Classical.choice, Quot.sound]`
- `LD8.extR3_F1_nonvacuity` (`Fin 6` `F₁` + `(5, 0)` witness): `[propext, Classical.choice, Quot.sound]`
- Exported barrier & helper theorems (`case_U_le_2_d8`, `case_U_eq_3_d8`, `case_U_eq_4_d8`, `case_U_eq_5_d8`, `case_U_eq_5_d8_of_del0`, `u4_algebraic_d8`, `extR3_F1_props`, `extR3_F2_props`, `extR3_vertex_cover_criterion`, `classify_five_vert_ge7_edges`, `p5free_card_edges_le`, `c6free_neighbor_p5free`, `c6free_neighbor_edges_le`, `conn_p5free_edges_le_card`, `delGraph_edges_le_h8`, `c6free_card_edges_le_h8`, `p3_plus_u_trigger`, `u3_accounting_exact`, `exists_unique_comp_five_of_del_ge7`, `u4_k2_2k1_contra`, `u4_p4_contra`, `u4_2k2_contra`, `u4_4k1_contra`): all `[propext, Classical.choice, Quot.sound]`.

## 4. Integrity & Hygiene Checks

- Banned tokens (`sorry`, `admit`, `axiom`, `implemented_by`, `@[extern`, `ofReduceBool`, `trustCompiler`, `native_decide`, `unsafe`, `partial`, `set_option`, `Mathlib.Tactic`, `import Mathlib` whole-library, `#eval`, `#reduce`): `0` hits across `src/LD8/*.lean`.
- `#print` outside `Main.lean` / `Sanity.lean`: `0` hits.
- `.olean` artifacts inside `/workspace/research/STRC6/ld8`: `0` (`all compiled outputs in /tmp/ld8/LD8`).
- SHA-256 verification (`HASHES.sha256` for `cckp43`, `ld3`, `ld10`, `ld8`, plus `PROOF_1C_D8.md.sha256`, `PLAN_1C.md.sha256`, `CRITIQUE_1C.md.sha256`): all passed pre- and post-replay.

Status: READY FOR VERIFY
