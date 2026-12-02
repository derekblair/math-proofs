# WORK IN PROGRESS — C8-free strong clique, k = 4, Δ = 10 (target bound 7(Δ−3) = 49)

**Status (2026-12-01 ~22:00 PST): native, Neon review pending. Every step of the argument has now been independently
hand-checked or independently computed (indep43/, indep_st/, indep_rest/ VERDICT, VERDICT2, VERDICT3). Part of it is Lean
(below); the rest is hand + computation, not yet Lean.** Stacked on #265 (Δ = 11). Draft; never merge.

## Independent audit (fresh agents, from the PROOF text only; own code)
H = hand re-derived, C = independently computed. Sources: indep43/SOUNDNESS.md, indep_st/VERDICT.md, indep_rest/VERDICT{,2,3}.md.

| Step (PROOF §) | Audit | Where |
|---|---|---|
| Framework: Tutte–Berge barrier U, \|U\|+T ≤ 7, counting, caps | H | VERDICT row 1 |
| ν(H) ≤ 7 | C (SAT) | VERDICT 1b |
| Cell list (13 cells) | H + C | VERDICT 2, cells.py |
| ex(8,9,10; C8) = 22, 24, 27 | C | VERDICT 2b |
| Lemma K7C (§A) | H + C (paths 0 failures; SAT at Δ = 7) | VERDICT 3 |
| SL, K4P, K4P′ (§B, §M) | H + C (4,300 real graphs) | VERDICT 4 |
| (4,2), (5,0), (3,3) (§C) | H | VERDICT 5 |
| (3,4)[2,2] (§C) | H | VERDICT2 |
| (2,5) thresholds, K6·K6 (§D) | H + C | VERDICT 6, indep_st |
| (7,0): 13 open vectors, 5 hand classes (§M) | C (w70.c) + H | VERDICT 7, 8 |
| (6,0), (6,1) bad 2 → K4P | C + H | VERDICT2 |
| (5,0), (5,1), (5,2) e_out ≤ 7 (w5_d10 bad 8 → K4P, §Q) | C + H | VERDICT2, indep43 |
| (5,2) e_out 8–10: Lemma Q + Δ = 10 cell closure (§V) | H + C (residual 0) | VERDICT3 |
| (4,3) e_out ≤ 11 (wud) | C | VERDICT2 |
| (4,3) QH: 1,237 closures, Mreq | C (exact match) | VERDICT2 |
| (4,3) ext43, STAR, gen43 R1–R5 (§N–§P) | C (all 233 jobs) | indep43 |
| (3,4) QH 78 closures, Hub′, §T | C + H | VERDICT2, indep_st |
| §S ladder, CH(9..13), (1,6), (0,7), (2,5) | H + C, **and Lean** | indep_st |
| §U Q-list completeness | H (trivial: all 365 connected 6/7-vertex graphs, 12–17 edges) | VERDICT2 |

Errata found by the audits and fixed: CRITIQUE E28 (R3 needs t ≠ t′), E31.5 (§T endpoint wording), E36 (§M class 5 / class 1
text), E38 (Lemma Q restated, (6,1) G[U], labelled-vector counts, 1,470 = 1,438 + 32), E39 (Δ = 10 cell closure for Lemma Q;
stale q52_reduce_d10.out regenerated). No soundness gaps were found.

## Lean (lean/, standard axioms only: propext, Classical.choice, Quot.sound; no sorry/admit/native_decide)
- K4D10S.ChordSound: certificate checker with a soundness proof; K4D10S.CH.*: CH(9..13) certificates (116 modules).
- K4D10M (Mathlib): Bridge, CHM (`chM`), D2C/DW (`d2c`, `d2cW`, Dirac via the Woodall dossier), LadA/Ladder/LadE/LadU
  (`lad_edges`, `cor13_edges` (1,6), `cor1415_edges` (0,7), `k6k6` (2,5)), SL (`sl`), K4P (`k4p`, `k4p'`). Axioms.lean prints all.
- Build: `lean/rebuild_all.sh` (Woodall oleans from the persistent copy lean/kglow_src via lean/kglow_rebuild.sh, then
  ChordSound, the CH certificates, then K4D10M). Every module is under 1,000 MiB peak memory.
- Not yet Lean: K7C, the §M class lemmas, Lemma Q's path facts, the cell-level counting, and the computational closures
  (§M vectors, wud, QH, ext43/STAR/gen43, §T). See LEAN_PLAN_K4D10.md rev 10.

Requirements for the computations: Python 3 with networkx (ortools 9.15 for the CP-SAT cross-checks), nauty 2.8.9 geng for
the legacy exterior lists (now superseded by §S/§T), a C compiler for lists/*.c.
