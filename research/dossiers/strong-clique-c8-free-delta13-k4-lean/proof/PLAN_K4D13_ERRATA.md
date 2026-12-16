# PLAN_K4D13 ERRATA (binding; coordinator, from CRITIQUE_K4D13.md READY-AFTER-FIXES; 1 BLOCKING, 2 MAJOR, 5 MINOR; math SOUND)
Precedence: this file > PLAN_K4D13.md > PROOF_K4D13.md where they conflict. The headline statement is unchanged.
E1 (BLOCKING-1): K4D13.Staircase_Realize_Low uses (hΔ : 2 * k ≤ Δ), NOT 2 * k - 1 ≤ Δ (ℕ underflow in KGLow.IsStaircaseValid's
   Δ - 2*k + 2 makes the line-170 omega false at Δ = 2k-1). Read PROOF §1.3 item 4, Lemma 6.2, §8 row 12 and PLAN lines 208/252/291/307
   with "2k ≤ Δ" (8 ≤ Δ at k = 4).
E2 (MAJOR-1): K4D13.Dense7_Core uses Option A: unchanged imports; local private card_cross_eq_sum_extNbrs; t3_u4_e18_eq70_absurd
   stated with the pure-decidable hypothesis (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 18; the delGraph bridge lives only in
   Wall1_D13's section ClassicalBridge. No Classical in Dense7_Core.
E3 (MAJOR-2): split #7 into K4D13.Wall2_Case2_D13 + K4D13.Wall2_D13 exactly as in CRITIQUE MAJOR-2 (11 K4D13 modules baseline).
E4 (MINOR-1): port-diff tags D-MOD, D-NS, D-DEDUP, D-NAME, D-THRESH (open ... KGLow; drop def IsStaircaseValid; rename to
   c2k_of_staircase_simpleCycle_2k_low) recorded in k4d13/PORT_DIFF_LOG.md and checked by tools/check_port_diff.py.
E5 (MINOR-2): local private int_sq_nonneg in Arith_D13.
E6 (MINOR-3): Wall1_D13 pre-split into Wall1_H13 + Wall1_T3 if > 350 LOC or > 950 MiB.
E7 (MINOR-4): copy+adapt all five tools (incl. compile_kglow.py -> compile_k4d13.py, run_audit.py); rewrite every hardcoded
   kglow path (DEFAULT_PROGRESS_MD, headers) to k4d13 before first run; upstream parity by normalized module path over the exact
   21 KGen + 38 KGLow subsets.
E8 (MINOR-5): table counts/citations as in CRITIQUE (documentation only).
E9 (memory, locked): every module TOTAL VmRSS ≤ 1000 MiB (module + --setup), measured by /proc/<lean pid>/status polling; any
   module over the cap is split, never excepted. NO Lean process may start while sched/memacct.py effective_free < 0; wait for
   the gate (it is the coordinator's precondition for launching the build).

Note (2026-12-03, Neon review #237 MINOR-3): the final package has 13 K4D13 modules (E3's 11 plus the P7Free_N7 and T3_K47
splits), and 4 scripts in tools/ (check_port_diff.py, compile_k4d13.py, gen_setup.py, lean_build.py) plus replay.sh. The audit
files are lean/audit/ (AuditAxioms.lean, AuditTypes.lean, tamper.py). run_audit.py was not shipped.
