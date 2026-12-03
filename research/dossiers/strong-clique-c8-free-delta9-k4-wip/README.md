# WORK IN PROGRESS: C8-free strong clique, k = 4, Δ = 9 (target 7(Δ − 3) = 42). Plan and feasibility only.

**Status (2026-12-03): WIP. This is not a proof, and there is no Lean code. Lean is BLOCKED until gates 0A, 0B and 0C pass**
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
