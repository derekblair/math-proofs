# WORK IN PROGRESS: C8-free strong clique, k = 4, Δ = 9 (target 7(Δ − 3) = 42). Plan and feasibility only.

**Status (2026-12-03): WIP. This is not a proof. Only gate-0C checker/probe Lean exists (lean_probe/); the main Lean development is BLOCKED until gates 0A, 0B and 0C pass**
(`PLAN_K4D9_ERRATA.md`). Stacked on #269 (Δ = 10). Draft; never merge.

- `PROOF_K4D9.md`: brainstorm, cell table, feasibility and plan by a fresh Neon (Gemini 4 Neon xhigh) session; verdict
  GO-WITH-RISKS. Not a proof.
- `CRITIQUE_K4D9.md`: an adversarial critique by a second, fresh Neon session. Verdict GO-WITH-RISKS: 3 BLOCKING, 5 MAJOR and
  4 MINOR findings. Lean must wait for gates 0A–0C.
- `PLAN_K4D9_ERRATA.md`: binding errata E1–E9 from the coordinator (native), with the revised Phase 0.
- Native experiments (not independent; Neon review pending):
  - `exp01/`: (4,3) sweep of all 4,888 Aut(F)-orbit vectors. With early-R2: 4,887 closed, 1 open, 697,622 leaves. Base: 8,656,602 leaves.
    `sweep43_r6.py` adds rule R6 (exp02): 4,888/4,888 closed, 699,043 leaves. `r6_selftest.py`: 7,753 conflicts, all real C8s.
    Δ = 10 calibration: 147/147 closed.
  - `exp03/`: (7,0) census by C_in deficit g. Open orbits: g = 0: 114, g = 1: 23, g = 2: 4, g ≥ 3: 0. The 141 orbits are gate 0A.
  - `exp04/`: genc8d7 counts (Δ ≤ 9, dense-free, C8-free) for gate 0B.
- `neon_scripts/`: the Neon sessions' scripts from /tmp/k4d9 and /tmp/k4d9crit, cited by line in PROOF/CRITIQUE. exp01 and exp03
  are native copies built on them.

The target sanity checks found no strong clique larger than 42; hairy K7 attains 42.

Gates (any failure means NO-GO for Lean):
- **0A**: close all 141 (F, m, g) orbits of cell (7,0) without solvers (current blocker).
- **0B**: a sound 9v → 10v → 11v completeness verifier for (2,5)/(1,6).
- **0C**: a Lean memory stress test of three worst-case modules, each ≤ 900 MiB.


## Gate 0A update (2026-12-03 07:20 PST)
Neon NK4D9A: GATE0A.md, "Gate 0A: CLOSED (141/141)" via five C_in-free, n-monotone, single-leaf rules (K13P, P3W, P5_Pair, P5P4_Pair, P4_Edge); scripts in neon_scripts/gate0a/. Native review: the rule proofs were checked by hand, exp07/rcheck.py re-checks 141/141 (Δ=9) and 13/13 (Δ=10), exp07/rsound.py is a soundness self-test, and exp06/satw.py is an independent SAT corroboration. Status: **native+Neon, independent verify pending** (a fresh verifier session has not signed off yet); not Lean. Second method: exp06/satw.py returns UNSAT on all 141 orbits (114 g=0 incl. #34 rerun at 1,200 s; 27 g=1/2 direct). exp07/rsound.py: 283 random instances, 0 rule firings on satw-SAT instances. Gates 0B (Neon NK4D9B running) and 0C (lean_probe/) in progress, so Lean stays blocked.


## Gates status (2026-12-03 08:45 PST)
- 0A: native+Neon. Second method satw 141/141 UNSAT; rsound 0 bad; Neon independent verifier NK4D9V (VERIFY0AB.md): PASS. A separate fresh executor verdict (VERDICT_K4D9_0AB.md) is pending, so treat 0A as independent verify pending until it lands.
- 0B: Neon PASS (1,317 modules), native rerun reproduced, NK4D9V: PASS (2 harmless prose slips at GATE0B.md:39,69).
- 0C: see GATE0C.md and lean_probe/ (CertX: early cap, early-R2, E6 cover-DFS).

## Gate 0C update (2026-12-03 09:30 PST)
- 0C: **PASS** for the (4,3) checker module types. Native, Neon review pending. Details in GATE0C.md and lean_probe/README.md.
- Lean now has CertX (early cap, early-R2, E6 cover-DFS) and R6 (R6B/R6). Each is proved sound, with standard axioms only.
- Results:

  | Vector | Modules | Max VmHWM | Proved |
  |---|---:|---:|---|
  | H1 C7_16_813 | 136 | 517 MiB | check43 = false |
  | q=8 D53_13_20_1 | 111 | 565 MiB | check43 = false |
  | q=10 synthetic | 242 | 842 MiB | check43 = false |
  | C7_10_289 (R6) | 34 | 731 MiB | ¬Hyp |

- Not measured: the 0A rule-table module and the 0B (2,5)/(1,6) modules.
- 0A/0B: independently verified (VERDICT_K4D9_0AB), see below.

## Gates 0A/0B independently verified (2026-12-03 09:30 PST)
- VERDICT_K4D9_0AB.md (fresh native executor; own code, evidence in indep_0ab/) gives **PASS for 0A and 0B**.
- Its minor errata E1–E3 are folded into GATE0B.md and GATE0A.md.
- Status:
  - 0A: **independently verified (VERDICT_K4D9_0AB)**, plus NK4D9V and satw.
  - 0B: **independently verified (VERDICT_K4D9_0AB)**, plus NK4D9V and a native rerun.

## Gate 0C fully green; build started (2026-12-03 10:47 PST; native, Neon review pending)
- Every planned module type is measured ≤ 842 MiB: (4,3) CertX/R6, 0A rules/tables, and 0B 9v tree / attachments / SC-cut /
  Deg9 / QH25. Soundness lemmas use standard axioms (K4D9A.Ax, K4D9B.Ax). See GATE0C.md.
- REVIEW_K4D9_LEAN errata are folded into PLAN_K4D9_ERRATA.md (MINOR-1 resolved by K4D9P.WF, MINOR-2 fixed).
- Plan: BUILD_PLAN_K4D9.md (phases B0–B6, about 16k–21k modules). Phase B0, the (2,5)/(1,6) certificate leaves (1,331
  modules), is building detached: lean_probe/build9.sh, log lean_probe/build9_B0.log, ETA about 12:10 PST.
- Status: still not a proof. Bridges, the other cells and the final assembly are not written yet (see the plan's "Known gaps").
