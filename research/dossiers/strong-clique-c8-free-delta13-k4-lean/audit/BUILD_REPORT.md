# K4D13 build report (coordinating session, 2026-11-30)

All times PST. All memory figures MiB (VmHWM kB / 1024, and max(VmHWM, ru_maxrss) in `BUILD_PROGRESS.md`).

## Toolchain and policy
- Lean v4.33.1, Mathlib `0df444a3`. `module` + `public import` + `--setup` JSON per module, `-j1 -M 1400 -s 65536 -DElab.async=false`.
- Every compile went through `run_low_lean_candidate_v3.sh 600` (via `tools/compile_k4d13.py`), one Lean at a time, with a
  1000 MiB per-process cap. From 16:08 on, every Lean start additionally waited for the host's `sched/memacct.py`
  effective_free ≥ 0. One earlier compile (16:08, `Arith_D13`, rc 1) was admitted by the runner's own gate while
  `memacct.py` read −1259 MB; this is logged in the research log.
- Build artifacts (`.olean`, `.ir`, `.setup.json`) live under `/tmp/K4D13/` on the build machine, not in this dossier.

## Who wrote what
| Module | LOC | Author | Final peak (MiB) |
|---|---:|---|---:|
| `HamConn7` | 340 | Hydrogen (compiled by Hydrogen, unchanged) | 862.6 |
| `P7Free_N7` | 148 | Hydrogen (split out of `N9_P7Free` by Hydrogen, unchanged) | 954.6 |
| `N9_P7Free` | 169 | Hydrogen (unchanged) | 827.8 |
| `Staircase_Realize_Low` | 186 | Hydrogen (port of `KGLow.Staircase_Realize`, unchanged) | 839.7 |
| `Arith_D13` | 127 | Hydrogen draft, finished natively | 273.2 |
| `T3_K47` | 186 | Hydrogen draft, finished natively | 807.7 |
| `Dense7_Core` | 223 | Hydrogen draft, finished natively | 808.0 |
| `Wall1_D13` | 332 | Hydrogen draft, finished natively | 836.2 |
| `Wall2_Case2_D13` | 223 | Hydrogen draft, finished natively | 901.1 |
| `Wall2_D13` | 204 | Hydrogen draft, finished natively | 838.0 |
| `Main` | 79 | Hydrogen draft, unchanged | 790.0 |
| `Sanity_HairyK` | 54 | Hydrogen draft, unchanged | 789.6 |
| `StabilityUnique_D13` | 251 | Hydrogen draft, finished natively | 816.4 |

"Unchanged" means byte-identical to the Hydrogen hand-off (SHA-256 recorded at 16:08 before any native edit).
Highest peak of any process during the build, failed iterations included: 968.3 MiB (`N9_P7Free` before Hydrogen split
off `P7Free_N7`). No process exceeded 1000 MiB.

## Native changes (after Hydrogen's quota stop, 16:07)
- `Arith_D13`: case 2a bounded via `betaIIZ ≤ betaStarZ` and `Int.mul_le_mul_of_nonneg_right`, then a case split on d with
  `omega`; case 2b gained `b ≤ b * b`.
- `T3_K47`: added `[Fintype V]` to two cardinality helpers; fixed an existential's orientation.
- `Dense7_Core`: `two_mul_completeEdges` re-stated relative to `G` (via induced edges ⊆ complete edges) to avoid a
  `(⊥ : SimpleGraph).edgeFinset` instance mismatch; small `let`/`rcases` repairs.
- `Wall1_D13`: a private `choose_two_le_half`; instance-independent cardinality rewrites
  (`Fintype.card_eq_nat_card`, `Nat.card_coe_set_eq`); removed a redundant `[DecidableEq V]` from
  `exists_dense7_comp_of_t3_ge_19` (it clashed with the classical instance and caused a whnf timeout); `replace` after a
  `let`; explicit T-value cases in `wall1_T_ge_4`; `classical` before one `by_cases`.
- `Wall2_Case2_D13`: cast normalisation (`simp only [Nat.cast_ofNat]`) before `omega`; the private lemma
  `case2a_refute_d13` gained the hypothesis `d + b ≤ 7`, discharged by `omega` at its single call site.
- `Wall2_D13`: cast normalisation in two lemmas.
- `StabilityUnique_D13`: the K₇ edge count re-stated relative to `G` (no `⊥` graph).

No public statement fixed in `PLAN_K4D13.md` was changed. `Main.lean` and `Sanity_HairyK.lean`, which hold the headline,
variants, sharpness and non-vacuity, are byte-identical to Hydrogen's drafts.

## Upstream reuse
21 `KGen` and 38 `KGLow` modules from #226, byte-identical to #226's dossier (`lean/KGen`, `lean/KGLow`), rebuilt from source.
One file is ported: `KGLow.Staircase_Realize` → `K4D13.Staircase_Realize_Low` (diff in `PORT_DIFF_LOG.md`).
