native gate-0C probe, Neon review pending; synthetic modules, not part of any proof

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
