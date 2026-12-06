native gate 0C, Neon review pending (H1/H2/H3 rows: synthetic probe modules; X1/X2/X3/K25 rows: complete checked certificates)

# GATE0C: Lean memory probe for k = 4, Δ = 9 (2026-12-03, PST)
Setup: lean_probe/ (README there). K4D9P = the K4D10G (4,3) certificate checker with only its three Δ constants changed
(capU, free, cond: 10 → 9). Every build used k4d10/lean/c.sh: memacct gate effective_free ≥ 0, one Lean via
run_low_lean_candidate_v3.sh, cap 1000 MiB. Over-cap runs were logged in k4d10/lean/notes/overcap.log and no oleans were kept.
Standard axioms only; no sorry/admit/native_decide; decide +kernel on concrete data only.

| Module (heaviest projected types) | q | leaves (.full) | VmHWM MiB | result |
|---|---:|---:|---:|---|
| K4D9P.Check / CtxT / Cert | – | – | 296 / 265 / 301 | ok |
| H1 (C7_16_813, F17, m=(5,8,5,8); the heaviest Δ=9 (4,3) vector) PtR0–6 / Up / Ctx | 7 | – | ≤ 384 / 458 / 516 | ok |
| H1 Part4868 (most .full) / Part1095 (largest) | 7 | 100 (3) / 100 (0) | 432 / 371 | ok |
| H1 FullPart1095 (synthetic: all 100 leaves .full) | 7 | 100 (100) | 482 | ok |
| H2 (D53_13_20_1, F18, m=(3,9,9,9)) PtR0–7 / Up / Ctx | 8 | – | ≤ 359 / 424 / 564 | ok |
| H2 ProbePart / FullProbePart (all .full) | 8 | 72 (1) / 72 (73) | 418 / 775 | ok |
| H3 (synthetic Q = K5+K5, q = 10) PtR0–9 / Up / Ctx | 10 | – | ≤ 423 / 425 / 719 | ok |
| H3 ProbePart | 10 | 72 (0) | 446 | ok |
| H3 Full1 / Full3 / Full12 / Full24 / Full48 / all-.full | 10 | 72 (1/3/12/24/48/72) | 856 / >1000 (killed at ~1,070–1,087) | **1 ok, ≥3 OVER CAP** |

Findings:
1. (4,3) at q ≤ 8 fits: the worst synthetic module (q=8, every leaf .full) peaks at 775 MiB, under the 900 MiB gate target.
2. **q = 10 .full leaves do not fit.** One .full leaf already costs ~856 MiB and three exceed the cap. This is because Ctx.adm
   enumerates List.range (2^q). Erratum E6 (minimal-cover DFS or explicit cover witnesses in .full leaves) is therefore
   mandatory before any (3,4) q = 10 module, and before q = 9 .full leaves (not measured).
3. **The unchanged K4D10 rule set is far too weak at Δ = 9.** For H1 it needs 627,264 leaves (64 .full), i.e. 8,688 part modules
   plus a 2.1 MB combine module, against 10,142 leaves with early-R2 + R6 in exp01. At q = 8 (H2) the tree did not finish in
   25 min. The K4D9 Lean checker must implement early-R2 and R6 (exp01), and the combine step must be hierarchical (≤ 100 imports).
4. The w6d/w70d tree module type (critique item iii) is no longer needed: gate 0A replaces it by one rule witness per orbit.
   The rule-table module has not been written yet, so it is not measured.

Gate 0C: PARTIAL. PASS for (4,3)-type modules at q ≤ 8 (max 775 MiB). FAIL for q = 10 .full leaves (1 leaf: 856 MiB; ≥ 3 leaves:
over cap) until E6 lands. NOT MEASURED: early-R2/R6 checker modules, the 0A rule-table module and the (2,5)/(1,6) 0B modules.


## Update 2026-12-03 09:30 PST: CertX (early-R2 + E6) and R6 in Lean
All sources are in lean_probe/src/K4D9P (see lean_probe/README.md). Standard axioms only: AxX / AxR6 print
[propext, Classical.choice, Quot.sound] for chkX_sound, check43_of_certX, wD_sound, r6_true, not_hyp_of_rec6, check43_sound and
K25.not_hyp. There is no sorry/admit/native_decide; decide +kernel is used only on concrete certificate data.

| Vector | q | leaves (r2 / r2E / fullD / r6) | modules | max VmHWM MiB (module) | result |
|---|---:|---:|---:|---:|---|
| X1 = H1 C7_16_813 (heaviest real Δ=9 (4,3) vector) | 7 | 10,142 (2,240 / 7,838 / 64 / 0) | 136 (125 part + 2 comb + 9 ctx) | 517 (Ctx; parts ≤ 481) | check43 = false proved |
| X2 = D53_13_20_1 | 8 | 8,116 (6,912 / 948 / 256 / 0) | 111 (99 part + 2 comb + 10 ctx) | 565 (Ctx; parts ≤ 519) | check43 = false proved |
| X3 = synthetic Q = K5+K5 (q = 10 stress) | 10 | 19,628 (7,161 / 11,444 / 1,023 / 0) | 242 (227 part + 3 comb + 12 ctx) | 842 (Part222; Ctx 721) | check43 = false proved |
| K25 = C7_10_289 (the only R6 vector) | 7 | 1,422 (445 / 812 / 164 / 1) | 32 + Final (33 total; erratum L-I5) | 731 (Final; parts ≤ 564) | ¬ Hyp proved (not_hyp_of_rec6) |
| Graph chain PathSpec…Sound (Δ=9 check43_sound), R6B, R6 | – | – | 13 | ≤ 761 | ok |

- The leaf counts match the Python mirrors (exp01) exactly.
- Every part module has ≤ 100 leaves, and every comb module has ≤ 90 imports.
- E6 cut the q = 10 cost: the old checker went over the cap with ≥ 3 .full leaves, while X3 modules carry up to 8 .fullD leaves
  each at ≤ 842 MiB.
- R6 for C7_10_289 needs the witness S = {2..6} with disjoint paths 2-0-3 and 4-1-5, plus spare_0 = spare_1 = 9 − 5 = 4. This gives
  Σ cap6 = 4 + 1 = 5 < nW_0 = 6.
- Box replacement at ~08:57: the X1/X2/X3 rows above were measured before it, with CertX before its helper rename. They are being
  rebuilt with the final sources in build_X*_r2.log. K25, R6, R6B and the graph chain were built after the replacement.

Gate 0C: **PASS** for the (4,3) checker module types. All measured modules are ≤ 842 MiB, under the 900 MiB target, including
the q = 10 stress vector and the R6 route. Still NOT MEASURED: the 0A rule-table module and the (2,5)/(1,6) 0B modules.
These are separate module types, not (4,3) checker modules.

Rebuild with the final sources (after the box replacement; build_X*_r2.log):
- X1: 136/136 rc=0, max 522 MiB, closed proved again.
- X3: 78/242 rc=0 so far, ≤ 724 MiB; still running (rebuild0C.sh, restartable).
- X2: queued after X3.

## Update 2026-12-03 10:37 PST: X2 rebuild, gate-0A and gate-0B module types (native, Neon review pending)
Rebuilds with the final sources finished: X2 111/111 rc=0, max 562 MiB; X3 242/242 rc=0, max 839 MiB; X1 136/136, max 522 MiB.

| Module type | module (heaviest emitted) | leaves | VmHWM MiB | soundness lemma (axioms) |
|---|---|---:|---:|---|
| 0A rule lemmas | K4D9A.Rules / Paths | – | 752 / 785 | k13p, p3w, p5pair, p5p4pair, p4edge ([propext, Classical.choice, Quot.sound]) |
| 0A closers + cell bridge (abstract context) | K4D9A.Defs / Close | – | 619 / 775 | cl9a_of, nW_cap (standard) |
| 0A rule table (all 141 (7,0) orbit vectors) | K4D9A.T.T1 (T0 697) | 70 | 712 | leaves [propext, Quot.sound] |
| 0B SC-cut lemma + Bool leaf soundness | K4D9B.SCCut / SCD / SCB | – | 745 / 210 / 758 | sc_cut, scOK_sound (standard) |
| 0B SC-cut leaves, 11v, 25 heaviest of 111 | K4D9B.S.H11 | 25 | 575 | leaves [propext] |
| 0B SC-cut leaves, 10v, 25 heaviest of 166 | K4D9B.S.H10 | 25 | 347 | leaves [propext] |
| 0B Deg9SatEdge lemmas + Bool test | K4D9B.SCCut / SCB | – | – | deg9_nbrs, deg9_noC, deg9_p7, aboundM_sound, deg9OK_sound (standard) |
| 0B Deg9SatEdge leaves (all 30 11v certs) | K4D9B.D.All | 30 | 448 | leaves [propext] |
| 0B QH on N ≤ 16 vertices + (2,5) test | K4D9B.QHN / QH25 | – | 268 / 235 | qhOK_sound ([propext, Quot.sound]) |
| 0B QH25 leaves (all 14 11v graphs, e = 25) | K4D9B.Q.Q0..Q2 | 5/5/4 | 467–471 | leaves [propext] |
| 0B attachments 10→11 (parent with most certs) | K4D9B.A.H11 | 100 | 249 | c8B_sound ([propext, Quot.sound]) |
| 0B attachments 9→10 (most iso certs, 49) | K4D9B.A.H10 | 100 | 259 | leaves [propext] |
| MINOR-1 well-formedness | K4D9P.WF | 4 | 739 | wf_static, wfX1..3, wfK25 |

- First SC-cut attempt: checkers in the Mathlib module SCB made each leaf module load Mathlib, and S.H11 went over the cap
  (1,069 MiB, killed, logged in k4d10/lean/notes/overcap.log). The checkers now live in the core module K4D9B.SCD; leaf modules
  import only SCD and stay ≤ 575 MiB.
- Every emitter re-verifies each certificate with neon_scripts/gate0b/gate0b.py before emitting it (emitqh, emitsc, emitd9,
  emitatt). SC-cut paths are emitted in both orientations, because CompP needs ordered end pairs.
- Audits: K4D9A.Ax and K4D9B.Ax print only standard axioms. There is no sorry/admit/native_decide; decide +kernel is used only
  on concrete certificate data.
- Not yet measured: the 9v base-tree module type (GATE0B Stage 1, ~729 modules). It is the K4D10Z.Chk type with the threshold
  38 instead of 40, a new .dense7 leaf and no .qh leaf, so it needs the port K4D9Z.Chk first. In progress.

## Update 2026-12-03 10:47 PST: 9v base-tree module type; gate 0C fully green (native, Neon review pending)
- New K4D9Z.Chk ports K4D10Z.Chk to Δ = 9 with these changes:
  - degree-sum threshold 38 (= 2·19) instead of 40;
  - no `.qh` leaf and no `QHres`;
  - new `.dense7` leaf, refuted by the Hyps field `nod7` (every 7 vertices span ≤ 17 edges; K7C, to be discharged by the
    bridge);
  - `Res`: equality with one of the root's labelled survivors.
- K4D9Z.Root is verbatim K4D10Z.Root without survs. gen0b/gen9z.py emits the GATE0B Stage-1 trees in the gen9lean layout,
  after re-verifying them with gate0b.verify_9v_base_tree.
- The 50 root patterns with 1 + k1 + k2 > d0 (no gate0b tree, infeasible because deg v1 ≤ d0) get the one-leaf tree `.deg 0 1`.
- Heaviest root (6,5,0): 3,663 leaves in 62 modules. All built rc=0, max 344 MiB, skeleton 253.
- **Gate 0C: fully green.**
  - Every module type of the plan has been measured ≤ 842 MiB, under the 900 MiB target: (4,3) CertX/R6, 0A rules/tables,
    and 0B 9v tree / attachments / SC-cut / Deg9 / QH25.
  - The kernel soundness lemmas for K13P/P3W/P5_Pair/P5P4_Pair/P4_Edge and SC-cut/QH/Deg9 use standard axioms only.
- The build plan is in BUILD_PLAN_K4D9.md. Phase B0 (1,331 modules) started at 10:46 PST (lean_probe/build9.sh, log
  lean_probe/build9_B0.log).
- Neon review NK4D9L2 (0A/0B Lean soundness) is running.
