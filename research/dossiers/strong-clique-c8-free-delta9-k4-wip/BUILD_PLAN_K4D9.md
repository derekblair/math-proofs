# BUILD_PLAN_K4D9 — full Lean build plan for k = 4, Δ = 9 (|C| ≤ 7(Δ − 3) = 42). Native, Neon review pending; not a proof.
Written 2026-12-03 10:46 PST, after gate 0C went green (GATE0C.md). Sources: lean_probe/src, oleans: STRC6/k4d9_olean,
RESUME markers: STRC6/k4d9_markers, driver: lean_probe/build9.sh (one Lean at a time through k4d10/lean/c.sh: memacct gate
before every module, flock runner, 1000 MiB cap with discard + overcap.log, 3 retries on environmental aborts, restartable).

## Module types and measured memory (gate 0C)
| type | measured worst (MiB) | packing used |
|---|---:|---|
| (4,3) CertX parts / ctx / comb | 842 (q = 10 stress), real vectors ≤ 565 | ≤ 100 leaves / part, ≤ 90 imports / comb |
| R6 / K25 Final | 731 | – |
| 0A rule lemmas / closers / tables | 785 / 775 / 712 | 70–71 vectors / table |
| 0B 9v base tree (K4D9Z.P) | 344 (whole heaviest root R650: 62 modules, skeleton 253) | gen9lean: weight ≤ 400, ≤ 100 leaves, ≤ 90 ext |
| 0B SC-cut / Deg9 / QH25 / attachments | 575 / 448 / 471 / 259 | 25 / 30 / 5 / 100 per module |

## Phases, module counts, order
Counts marked * are exact (the emitted lists); the others are estimates from PROOF_K4D9.md §3 and the gate experiments.

**B0 — (2,5)/(1,6) certificate leaves (GATE0B Mode A). Generators: all written. 1,331 modules*. STARTED.**
List: lean_probe/buildB0_list.txt, in this order:
1. K4D9Z.Chk, Root, Surv (3*).
2. K4D9Z.P.* (775*: 725 tree parts for the 70 feasible roots, plus 50 one-leaf `.deg 0 1` roots with 1 + k1 + k2 > d0),
   then K4D9Z.Roots (120-root dispatch).
3. K4D9B.Att; then attachments A9.M0..346 (9→10, 34,687 certs) and A10.M0..180 (10→11, 18,051 certs) (1 + 528*).
4. K4D9B.QHN, SCD; SC-cut S11.M0..4, S10.M0..6, S9.M0 (2 + 13*).
5. K4D9B.D.All (Deg9, 30), QH25, Q.Q0..2 (QH25, 14), T10 (10v e = 25: Deg9 + QH), SCCut, SCB (8*).
ETA: about 3.5 s/module measured (R650: 61 modules in 181 s), so about 80 min (done around 12:10 PST).

**B1 — (4,3) cell (K4D9P CertX). Generators: emitX.py per vector (written). About 9.5k–12k modules (estimate).**
- 4,888 Aut(F)-orbit vectors over 286 Q, 699,043 leaves (exp01 + R6, exp02). Parts hold about 75 leaves → about 9.4k parts.
- Needed first: share one Ctx per (Q, F) job (1,389 jobs) instead of per vector. Ctx is about q + 2 modules per vector, which
  would give about 54k modules. Pilot: the 20 largest jobs, measured before the full emission. Then add WF checks per vector
  (K4D9P.WF), and the `Cell/Jobs` two-level dispatchers (≤ 60 jobs each).
- Still to write: the (4,3) cell bridge (QTree completeness for 7v E = 10..16; go6 for 6v; SC-cut + gen43 for 5+3/5+2), and
  Aut(F) transport.

**B2 — (7,0) cell. About 1k–3k modules (estimate).**
- Done: K4D9A rules, closers and tables (141 vectors).
- Still to write: the Δ = 9 w70d tree (port of k4d10/w70d10/gen10.py; 791 bad → 141 orbits), the bridge from extNbrs /
  IsStrongCliqueSet to the abstract cell context of cl9a_of, and the orbit transport.

**B3 — (2,5)/(1,6) bridges (hand-written, about 20–40 modules).**
- e-embedding bridge: K4D10Z.Bridge style, but at 10/11 vertices (K4D10Z.Bridge was 903 MiB at 9 vertices, so split it).
- Normalisation (K4D10Z.Norm verbatim, with hsum 38 and the nod7 field from K7C).
- Exhaustiveness of the attachments: DeltaLe3 (δ ≤ 3) + per-parent subset lists. The Lean lemma maps every H ∈ S(10,22) /
  S(11,25) to a (parent, N) pair.
- SCCyc(9..15) (7 certs, with ChordSound chk), [4,1] (part41, 12v), and the pure-math closures (7+6, 8+6, 7+7, [3,3], [3,2]).
- Counting: QHres/Deg9 ⇒ |C| ≤ 42 at the cell level, and U_sc(11) ≤ 26 ⇒ U_sc(13) ≤ 33.

**B4 — (3,4) cell. About 2.7k–4.4k modules (estimate).**
- K4D9Z-style Big34_9 at e ≥ 16 (6a + 2e ≤ 78), plus Big34_8. This uses the 2-level individualisation tree with QH leaves,
  which is a different Chk instance from the B0 tree.
- genU(3) on 216 9v + 18 8v + 40 [3,1] + 4 [2,2] survivors.

**B5 — remaining cells (about 1k modules, estimate).**
- (5,2): Lemma Q3/Q3′ + genU(5). (6,1): genU(6). (3,3): QH + genU(3). (4,2): gen43.
- (5,0)/(5,1)/(6,0): w5/w6d verbatim at D = 9.
- Frame K4D9F: Tutte–Berge, the 23 naive-OK cells, (0,7) via SCCyc + ladder U_c,9.

**B6 — assembly (K4D10Z style), axiom audit, scratch rebuild.**
- K4D9Y.Thm: the conditional theorem, as K4D10Y.Thm with the open cells as hypotheses.
- K4D9.Thm: `c8free_strongClique_le_d9 (hmax : G.maxDegree ≤ 9) … : C.card ≤ 7 * (9 - 3)`, plus the `…_maxDegree_d9` and
  `…_fin_d9` variants. Statement shape verbatim from K4D10Z.Thm, discharging the hypotheses with B1–B5.
- Thin private-import interfaces K4D9.I.* keep every file's transitive public closure ≤ 400 modules.
- Checks: `#print axioms` gives [propext, Classical.choice, Quot.sound]; no sorry/admit/native_decide; byte-identical
  regeneration; unattended scratch rebuild.

Total: about 16k–21k modules (with shared Ctx). At about 3.5–6 s/module that is about 16–35 h sequential, plus generator work.
The B1/B4 generator ports and the B2/B3 bridges are the critical path, not Lean CPU.

## Known gaps (not yet proved in Lean; each is a build item above)
- Cell bridges for every cell.
- (2,5)/(1,6): attachment exhaustiveness, DeltaLe3, nod7 discharge (K7C), SCCyc, part41.
- The (7,0) w70d tree.
- (4,3) completeness (QTree / go6) and the Ctx sharing.
- The (3,4) Big34_9/8 trees and genU.
- The remaining small cells, the frame, and the final assembly.

## Status update 2026-12-03 11:03 PST
- B0: running (queue9.sh), 334/1331 at 11:03, about 2.5 s/module, so done around 11:45 PST.
- B6 (early, conditional skeleton): K4D9F.Frame (`k7c_dense9`, `frame9`) and K4D9F.MainC (`OpenCell9`, `OpenCells9`, `le42_of_cells`:
  |C| ≤ 42 from the 13 open cells (0,7) (1,6) (2,5) (3,3) (3,4) (4,2) (4,3) (5,0) (5,1) (5,2) (6,0) (6,1) (7,0) as hypotheses; every other cell
  closes by 9u + hD t ≤ 42). List lean_probe/buildB6_list.txt (357 modules = the K4D10F.Ext closure: 17 KGen + 9 KGLow + 329 K4D10F/G/M/S
  + 2 K4D9F), built into k4d9_olean through src symlinks (excluded from the PR sync). Queued after B0 and before the B1 pilot. This is a
  conditional theorem only.
- Neon review 2 (REVIEW_K4D9_LEAN2.md): PASS, 0 BLOCKING. Errata L2-* are in PLAN_K4D9_ERRATA.md. Added to the B3 gaps: `ecount 11 A = 25` for the 14
  QH25 leaves; exact `g = has A` transfer for `deg9OK_sound` (ecount/degA); the mask lemma
  `S &&& (2^N − 1 − maskOf S9) = S ↔ ∀ v ∈ S9, ¬ S.testBit v`.

## Status update 2026-12-03 11:59 PST — B0 COMPLETE
- B0: 1331/1331 rc=0 (finished 11:56 PST), max VmHWM 557 MiB (S11.M0); over-cap 0.
- B0x (errata closure + full audit): AttDeg, WFB/WF (729 MiB), AxL.Cmd/Bad/SelfTest, AxL.Z (832 MiB: 1,062 constants under K4D9B/K4D9Z/K4D9P,
  axioms ⊆ {propext, Classical.choice, Quot.sound}) and AxL.A (562 MiB: 54,501 constants, axioms ⊆ {propext}). All rc=0.
- B6 skeleton (357) is running; then the B1 pilot.

## Status update 2026-12-03 12:33 PST — B6 skeleton complete, B1 leaves building
- B6 skeleton: 357/357 rc=0 (12:07 PST). K4D9F.le42_of_cells is axiom-clean (K4D9F.Ax).
- B1 pilot: 152/152 rc=0 (12:11 PST). B1 full emission: 4,887/4,888 vectors CertX-closable, giving 20,427 modules (1,982 PtR, 4,887 Ctx, 8,669 Part,
  4,889 Comb). Vector 142 (10|C7_10_289|12|6,8,8,8) is CertX-open and needs R6 certificates (phase B1-R6, emit6.py logic). The build
  (lean_probe/buildB1_list.txt via queue9) started at 12:33 PST; at about 2 s/module that is about 11–12 h, so done around 00:30 PST Dec 4.
- Still unwritten (the blocker for the unconditional theorem): every OpenCell9 discharge needs its cell bridge from (G, C, U) to the
  finite checkers. That is B1 (4,3): QTree/go6 completeness, Aut(F) transport, vector-filter soundness. B2 (7,0): Δ=9 w70d tree + bridge. B3 (2,5)/(1,6):
  e-embedding, Norm, DeltaLe3, attachment exhaustiveness, SCCyc, part41, counting. B4 (3,4): Big34_9/8 + genU(3). B5: (5,2) (6,1) (3,3) (4,2) (5,0) (5,1) (6,0) (0,7).

## Status update 2026-12-03 14:06 PST — B5: (4,2) (5,0) (5,1) (6,0) discharged; (4,3) link queued
- **K4D9F.B5 `le42_of_cells9`**: |C| ≤ 42 from **9** open-cell hypotheses (0,7) (1,6) (2,5) (3,3) (3,4) (4,3) (5,2) (6,1) (7,0). rc=0;
  K4D9F.AxB5: `#print axioms` = [propext, Classical.choice, Quot.sound], `#audit_axioms` over K4D9F/K4D9V/K4D9X + cell42 (145 constants) standard only.
  - (4,2): K4D9P.Cell42.Comp (`comp_shape9_2`: T = 2, E ≥ 10 ⇒ |Wset| ≤ 5) + Cell42.Main (`cell42_d9`: E ≤ 9 closeLow, E = 10 ⇒ Q = K₅ ⇒ the (4,3) K₅ job) + K4D9F.C42.
  - (5,0): K4D9F.Cell50 (hand: n_x ≥ 7, e(G[U]) ≤ 2, cyclic non-edge 4-tuple + sharp lemma; port of K4D10F.Cell51).
  - (5,1): K4D9V (w51d9/s5_9.py + gen5_9.py: w5 at D = 9, 156 leaves, 0 open, no K4P; 13 tree modules + Defs/Var/Graph).
  - (6,0): K4D9X (w60d9/s6_9.py + gen6_9.py: w6d at D = 9, 1089 leaves, 0 open, no K4P; 124 tree modules + Defs/Var/Graph).
    The generators use a private-import firewall (each tree module imports Var + its child modules privately); the heavy
    `w6_fffff*` subtree is emitted one small theorem per module (two over-cap attempts logged in k4d10/lean/notes/overcap.log).
- (4,3) link: generator cell43/gen_link9.py also emits K4D9P.Cell43.Main9 (cell43_d9); K4D9F.C43 (openCell9_43) and K4D9F.Main12
  (12 hypotheses) are written; lean_probe/buildL43_list.txt (1,879 modules) is queued in queue9.txt after buildB1.
- Neon review 3 (REVIEW_K4D9_LEAN3.md): mathematically 0 errors in the (4,3) glue, gen_link9.py, (4,2), (5,0), (5,1), (6,0), K4D9F;
  1 BLOCKING compile bug (w5_/w6_ root name) and 2 MINOR — all already fixed (see PLAN_K4D9_ERRATA.md L3-*).
- Next: NU-generic genU layer (Neon design DESIGN_NU.md, in progress) for (3,3), (3,4), (5,2), (6,1); then B2 (7,0), B3 (2,5)/(1,6), (0,7).

### Status 2026-12-03 15:13 PST — cell (3,3) closed (native, Neon review pending)
- `K4D9F.openCell9_33 : OpenCell9 G C hC 3 3` (K4D9F/C33.lean), DESIGN_NU §4 Route B, simplified: accounting only via `nx_lb9`
  (n_x ≥ 25 − E, E ≤ hD 3 = 17 ⇒ E ≥ 16, |Wset| = 7 by `comp_shape`); Q-list roots `QT.E16/E17.root` + U-free Lemma QH
  (new `K4D9P.QHV`: `HQ`, `HQ.deg`: deg_C(x) ≤ A for every x ∉ Q; `CoreQ`, `coreQ_close`) with cores `Q33.K16/K17`
  (A = 5, relabelled R0..R4 certs) ⇒ n_x ≤ 5 < 8; survivor 2097120 (K6 + pendant, E = 16) ⇒ e(G[U]) = 0, n_x ≥ 9 and hand
  lemma `K4D9P.Q33.k6_in_33` (Q33/K6.lean; DESIGN_NU §4.2, step 3 replaced by a direct C8 u w1 a c c c b w2).
- `K4D9F.le42_of_cells8` (K4D9F/B8.lean): **8** open-cell hypotheses (c07 c16 c25 c34 c43 c52 c61 c70).
- AxB8: standard axioms only (37 constants). Max VmHWM 942 MiB (AxB8); C33 884, B8 843.
