# PLAN_KGL_ERRATA.md (coordinator, BINDING): fixes from CRITIQUE_KGL.md (Verdict READY-AFTER-FIXES, 0 BLOCKING, 6 MAJOR, 5 MINOR)
PROOF_R1.md and PLAN_KGL.md are not edited; where this file conflicts with them, this file wins.
E1 (MAJOR-1): Lemma 7.4 identities corrected exactly as in CRITIQUE_KGL Part 5 MAJOR-1 (line 775: s_J(2d+6); line 791: 2 d s_J).
   KGLow.Staircase_Arith encodes the corrected identities (prove them, do not trust them).
E2 (MAJOR-2): k = 4 corollary: Wall 1 covers T in {3,4,5,6,7} (largeT_k4_bound_slack incl. T = 3, |U| <= 4, no "-2"), Wall 2 covers
   T in {0,1,2}. Lean must cover every T; any uncovered case = STOP with GAP.
E3 (MAJOR-3): Lemma 9.2 Case 5 split: i = 2 or i = p closes directly via u_1 u_p; splice only for 3 <= i <= p-1 (p >= 4).
E4 (MAJOR-4): WoodallThm4Prop k is stated on Fin n (Type 0) and transported via Fintype.equivFin; the public Woodall theorems stay
   universe-polymorphic.
E5 (MAJOR-5): pre-split StabilityUnique into KGLow.StabilityUnique_Iso + KGLow.StabilityUnique (19 modules); shared private
   boundary_witness in Sanity_HairyK. Every module <= 395 LOC.
E6 (MAJOR-6): new public lemma card_edgeFinset_add_inducedEdges_le_delGraph in KGLow.No3T_Accounting; CliquePaddedWoodall imports it.
   Never edit KGen; never rely on KGen private declarations.
E7 (MINORs 1-5): apply as written (W4 boundary case via connectedness of F - v_1; correct Mathlib line refs; build the 21 frozen KGen
   oleans from UNMODIFIED STRC6/kgen/src into /tmp/KGLOW/kgen_olean with -R /workspace/research/STRC6/kgen/src and their own setup
   JSONs, check their sha256 against STRC6/kgen/OLEAN_HASHES_build.sha256; tools write progress to STRC6/kglow/BUILD_PROGRESS.md
   only; keep the Woodall_Vine F1 split ready at 950 MiB; doc notes).
E8 (memory, user's locked policy, = KGen E2/E7): every module TOTAL VmRSS max(VmHWM, ru_maxrss) <= 1000 MiB, measured from
   /proc/<pid>/status and getrusage, never from d6sat logs. Over: split (F1). The 2000 MiB exception is NOT the builder's call: STOP
   with "BLOCKED: memory <module> <numbers>".
E9 (Woodall fallback, coordinator): if the self-contained Woodall proof cannot be completed in Lean (not just hard), do NOT
   weaken silently: STOP the Woodall stack, record exactly which lemma failed and why in BUILD_REPORT.md, finish M1 (headline
   parametric in WoodallThm4Prop, clearly named ..._of_woodall) + the unconditional k = 4, Delta >= 14 corollary, and end with
   "Status: READY FOR VERIFY (PARTIAL: Woodall open)". The coordinator then commissions a substitute.
