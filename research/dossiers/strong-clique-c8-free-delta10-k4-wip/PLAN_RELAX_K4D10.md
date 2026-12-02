# PLAN_RELAX_K4D10: a Lean-certified relaxation for the solver-only cells at Δ=10 (native, Neon review pending)
Rev 1, 2026-12-01 ~17:55 PST. Deadline for this report: Wed 2026-12-02 23:00 PST (agy reset about 23:05).
Rules: memory gate before every Lean start; one Lean at a time; ≤ 1000 MiB VmHWM and ≤ 100 leaves per module; axioms
⊆ {propext, Classical.choice, Quot.sound}; commits go to draft PR #269 (never merged); author set per commit; delete only my own scratch.

## 0. Targets (solver-only pieces after rev 4 of PROOF)
R1. (7,0): 13 bad vectors in 5 G[U]-classes, typecp (u = 7, q = 0, core = U).
R2. (4,3): 233 QH-open (Q, F) jobs, typecp2 (u = 4, q = 6, 7 or 8, core ≤ 12).
R3. geng facts: component lists n = 8..13 (connected, Δ ≤ 10, C8-free, no dense 7-set) and ex(n,C8) for n ≤ 13 plus the
    14-vertex fact, used by (1,6), (2,5), (3,4)[4] and (0,7).
Also solver-only but small: (5,·)/(6,1) typecp2 residues (cells_w5, cells_5/6_none). List them in phase A and treat them like R2.

## 1. Architecture: "Relax" = a finite certificate-checkable abstraction
A cell violation (a C8-free G with strong clique C, |C| ≥ 50, barrier data (U, Q, F)) gives **TypeData**:
- core booleans g(a,b) (G-edges in the core) and c(a,b) (C-edges in the core);
- for each external vertex w ∈ W, its type (S_w, T_w): S = N_G(w) ∩ core, T = N_C(w) ∩ U, with T ≠ ∅;
- counts t(S,T) = #{w : type (S,T)}.
**Soundness theorem (Lean, phase B):** the TypeData of a violating configuration satisfies every typecp2 constraint
family: degree, |C| ≥ target, nmin, core/core strong clique, core/ext cover, ext/ext sharp (min(A,B) ≤ 2) and connector
C8s (Hall). Each family is a separate Lean lemma about a SimpleGraph on an arbitrary vertex type with a Finset core.
**Certificate (phase C):** infeasibility of the constraint system for the fixed (u, F, Q) data.
- C-CNF (as asked): unary/binary-encoded counts, CNF plus LRAT, checked by LRATK2.
- C-LP (fallback; decided by gate G1): a case tree over the core booleans and disjunctions, whose leaves carry
  Farkas certificates (exact rational, cleared to Int) for the linear system over t. A Lean checker over Int with a
  soundness proof (linear combination of valid inequalities gives 0 ≥ 1). Kernel Int arithmetic is GMP-accelerated.

## 2. Phases and gates (measure before building)
A. **Measurements (gate G1, first 3–4 h).** For one R1 residue (smallest, B1) and one R2 job (median CP-SAT time):
   A1. emit the C-CNF (search/relaxcnf.py), count clauses, run CaDiCaL (≤ 30 min, ≤ 3 GB) and get the LRAT size and
       the gen_lratk2 core and hints;
   A2. emit the C-LP tree (search/relaxlp.py: branch-and-bound on GLOP with exact Farkas recovery in Fractions) and count
       leaves and total certificate size.
   G1 decision: a route is viable iff, per residue, the Lean data fits in ≤ ~50 modules (total for all R1+R2 ≤ ~3,000
   modules at ~10 s each, i.e. ≤ 9 h of builds). Otherwise both routes are a dead end at this scale; report.
B. **Soundness formalization (Lean, Mathlib).** B0: the bridge for the 8-vertex end-to-end test (ExC8N8 ⇒ "every
   SimpleGraph (Fin 8) with ≥ 23 edges has a C8"); it de-risks Mathlib-import memory and the cycle-clause
   generation-equality pattern. B1: TypeData definitions. B2: one lemma per constraint family. B3: encoding lemma
   (TypeData satisfies the constraints ⇒ the CNF assignment satisfies, or ⇒ the LP certificate yields a contradiction).
   Reuse the K4D11 graph library (c2k_of_simpleCycle_2k_list, sharp lemma, card_extNbrs) wherever possible.
C. **Certificates** for every R1/R2 residue, sharded; build sequentially under the gate (lean/buildlist.sh).
D. **R3 replacement (math, parallel to builds).** Goal: avoid n = 13–14 enumerations. Ideas, in order:
   D1. (0,7): every component is factor-critical with Σ k_i = 7 and Σ e_i ≥ 50. e/k > 7.14 forces some k ≥ 4. Use a
       *weaker* bound than ex: e.g. "C8-free, Δ ≤ 10, strong clique and factor-critical on 2k+1 vertices ⇒ e ≤ 7k" via
       the K4D11 machinery (barrier recursion inside the component). Check numerically first (geng data).
   D2. Degeneracy: δ(Q) ≤ d gives e(n) ≤ e(n−1) + d; we only need e(13) ≤ 42 (+ the 14-vertex case), chained from a base
       that Lean can enumerate (n ≤ 8–9?), plus a proven min-degree bound for C8-free graphs with many edges.
   D3. A different decomposition of (1,6)/(2,5)/(3,4)[4]: use K7C-type dense-set lemmas so that only components without
       a dense 7-set remain, then bound those by D1/D2.
E. **Generator fix:** copy gen_lratk2.py to k4d10/lean/tools/gen_lratk2_k4d10.py with beq fuel+1 (the depth bug). The
   original stays untouched.

## 3. Order of work
E (10 min), then A1/A2 (G1), with B0 (Lean) in the gaps. Then B1–B3 if G1 passes, then C; D runs alongside throughout.
Log every step to LOG.md. Commit to #269 at each milestone.

## Status (rev 1a, 2026-12-01 ~18:20 PST)
- E done (lean/tools/gen_lratk2_k4d10.py).
- G1 FAILED for C-CNF, C-LP and C-PB (CRITIQUE_RELAX "G1 measurements"). B and C not started (binding X1/X2).
- Running: search/exact70.sh, an independent Exact cross-check of all 13 (7,0) residues (no proofs).
