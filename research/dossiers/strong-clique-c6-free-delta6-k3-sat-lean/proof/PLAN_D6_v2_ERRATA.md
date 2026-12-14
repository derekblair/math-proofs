# PLAN_D6_v2 errata (coordinator, 2026-11-30 01:45 PST): BINDING for the build; PLAN_D6_v2.md itself is frozen (not edited).
Source: STRC6/d6sat/PLAN_D6_v2_CHECK.md (fresh Neon, Plan: READY-AFTER-FIXES) and STRC6/d6sat/RUNNER_REVIEW2.md.
E1 (F1) J06_P0_r12 cake_lpr_safe need 300 -> 400 (every cake_lpr_safe call must use need >= 301, the heavy memacct.py path).
E2 (F2) All pure-Init computable defs (Lit..cnfD6_valid, leafIdD6, cnfD6Gen) live in CNFCore_D6 (~420 LOC, zero Mathlib);
        CNFSemantics_D6 sits downstream of CNFCore_D6; Fallback F3 bridges import CNFCore_D6 (no orphaning). See CHECK §5 item 2.
E3 (F3) Proof-only tactic imports (Mathlib.Tactic.{Ring,Zify,Linarith,IntervalCases}) are PRIVATE `import`, never `public import`,
        in Core.Budget_A/B and everywhere else they are only used in proof bodies.
E4 (F4a) RUN=/workspace/research/STRC6/d6sat/run_low_d6.sh (0755, sha256 f4247b98...; = v2 + RUNNER_REVIEW2 §5 diff; smoke-tested).
        Gate 0R is DONE. Never use run_low_d5.sh, run_low_d6_candidate.sh or _v2.sh.
E5 (F4b) Total VmRSS is recorded for EVERY lean process by the coordinator's passive watcher (STRC6/d6sat/vmhwm_watch.py, running)
        into /tmp/D6SAT/vmhwm.log (VmHWM, peak anon+shmem, target .lean; "OVER_1GB" flag). After each compile copy that module's
        line into BUILD_PROGRESS.md. Any OVER_1GB module must be split (<=200 LOC pieces) and recompiled; only if splitting truly
        cannot bring it under 1000 MB, record the reasoning for the coordinator (2000 MB both-agree exception; >2000 MB -> STOP).
E6 (F4c) Run pilot_gen.py via "$RUN 250 python3 -B ..."; redirect cadical stdout to $DIR/lrat/<ID>.cad.out; .cnf sum ~5.8 MiB.
E7 (F4d) DAG: BridgeD6_Clauses depends on ProfileSortD6_Stage3 + Core.SortedWitness + CNFCore_D6; LeavesD6_Cov joins
        LeavesD6_Data + BridgeD6_Main + ReduceD6 (as in the §5.2 table).
