# Cap sets in F_3^10 (and PG(9,3)): negative results and tools

**Status: NEGATIVE RESULTS / TOOLS NOTE. No new bound is claimed.** Work by Dee's research agents, Dec 2026.
Records we tried to beat: r_3(10) >= 2432 (Edel), r_3(11) >= 5744, r_3(12) >= 12928 (Holden, arXiv:2611.19543, and Edel's tables).
None was beaten. Every route below was evaluated with exact cap checks (`capset/hp_cap.py:is_cap`), not just search scores.

## What was tried (best exact values; see `capset/RESULTS.md` for details)
| Route | Best | Needed |
|---|---|---|
| Holden reflection lift R2, m=6 fibers | 288 -> 2304 | > 2432 |
| PG(9,3) extension of the 1104-cap by free directions | 1184 (route ceiling 1196) | > 1216 |
| 5-label carriers K=4 / K=5 | 40 (max) / 2124 | > 2432 |
| Rainbow carriers K=2,4,5,6 | 2208 / 2336 (provable ceiling 2360) / 2311 / 2304 | > 2432 |
| Hill-split X2 | 32 | 47 |
| Kramer-Mesner over the Singer cycle of PG(9,3) | 671 (d=11 + Frobenius) | > 1216 |
| Signed-support orbit caps, n=6..9 | 112 / 200 / 448 / 880 | records |
| Symmetric R2, m=5 (PG(8,3)) | 480 | > 542 |
| Neon's order-4 rotation lift L4 (complementary-rule product) | 2304 (alternating fixed point) | > 2432 |
| Kramer-Mesner sign/permutation orbits ("Bridge" parity codes), 134-624 orbits | 1216 (= 2432 affine) | > 1216 |

## PG(7,3) 256-cap: verified, but NOT new
`capset/pg73/pg73_256.txt` is a complete 256-cap in PG(7,3) (checker `capset/pg73/check_proj_cap.py`, plus an independent check by Neon).
Edel's table lists 248, but the FunSearch 512-cap in F_3^8 (Romera-Paredes et al., Nature 2024) is centrally symmetric with 0 not in it,
so its quotient by +-1 already gives 256. This is an implicit corollary of FunSearch, not our result (see `neon/REVIEW_PG73.md`).

## Contents
- `capset/` exact checker (`hp_cap.py`), C local-search codes (`hg_ils.c` generic weighted hypergraph ILS, `lift_ils*.c`, `proj_ils.c`, `km/km_ils.c`, `signed/gen_signed.c`),
  hypergraph generators, SAT attempts, seeds, run logs, `bridge/` (Kramer-Mesner sign/permutation orbit models; `rc2_hg.py` exact MaxSAT).
- `neon/` independent AI review (Neon): brief, `CAPSET_IDEAS.md`, `CRITIQUE_SHORTLIST.md`, `REVIEW_PG73.md`, session capture, and Neon's `km_parity_test.py`.
  Neon's literature citations were spot-checked only partly; treat them as leads.
- `PLAN.md` the shortlist of higher-profile targets with odds.

## Reproduce
Scripts expect Holden's repository at `../refs/capset-constructions` (https://github.com/holdenmatt/capset-constructions; `code/hill.py`) and the absolute path
`/workspace/research/HIGHPROFILE/...` in `bridge/km_dump.py` / `neon/km_parity_test.py`. Compile C with `gcc -O2 -o hg_ils hg_ils.c` etc. Python needs `python-sat` for SAT/MaxSAT.

## Exact solve (inconclusive)
- RC2 MaxSAT (`bridge/rc2_hg.py`, CaDiCaL 1.9 backend, stratified) on the 134-orbit model Bridge[10,3,4]+S3xS3 (1316 pair + 10977 triple conflicts)
  did **not** finish within its 50-minute limit (1 core, about 195 MB) and printed no bound. So optimality of 1216 in this model is **not** proved;
  only local search (best 1216) is reported.
