# [HP] Cap-set attack: results so far (exact; independent checker hp_cap.py:is_cap). No record claimed.
Target: r3(F3^10) > 2432 (also 1104 n=9, 5744 n=11, 512 n=8, 236 n=7).
| Route | Best found | Needed | Status |
|---|---|---|---|
| R2 reflection lift, m=6 (source in F3^8) | T=288 -> 2304 | T>=305 | stuck (ILS from R2(Hill) seed and random) |
| R2 lift m=5 (n=9) | 138 (=Holden 1104) | 139 | Holden local optimum for ILS |
| R2 lift m=4 (n=8) | 64 (=512) | 65 | random ILS reaches 512 exactly, never 520 |
| R2 lift m=3 (n=7) | 25 -> 200 | 30 | far |
| PG(9,3) cap from 1104 + free dirs, doubled | 1184 -> 2368 | 1217 | dead: only 92 free dirs; others mult>=20 (64 of mult 2) |
| 5-label carriers K=4 | total 39-40 (Holden 40) | - | K=4 cannot exceed Holden's multiplier |
| 5-label carriers K=5, 236 weights | 2124 | 2433 | plateau |
| 5-label carriers K=5, 288 weights (n=11) | 4672 | 5745 | plateau |
| 3-label rainbow carriers K=2 exhaustive, 1104 sections | 2208 | 2433 | dead (Pareto {(2,2,2),(3,1,1),(4,0,0)}) |
| 3-label K=4, 236 t-sections (12,112,112) | 2336 | 2433 | provably <=2360 (pair unions are caps <=20) |
| 3-label K=5, Hill sections (45,45,22) | 2311 | 2433 | bound 2520, search far below |
| 3-label K=6, 45-cap sections (18,18,9), seed Holden P,Q1,Q-1 | 2304 | 2433 | 15 min ILS: no gain. Hill-split subproblem (X0uX1=Hill 112): max |X2| found 32 (=Holden Q-1; random start 25), need 47 |
| SAT: R2 lift m=3 T>=26 (n=7 208) | T=25 SAT in 2 s; T=26 undecided after 100 s | - | naive SAT too slow for m=4 T=65 |

## Round 2 (Neon ideas, 2026-12-05 11:50-13:00 PST)
- L4 order-4 rotation lift (complementary-rule product): alternating carrier(K=4)/fiber(F3^6) ILS converges to fixed point 2304 (X=(6,20,16), (C,A1,A2)=(32,80,32)). < 2432.
- Kramer-Mesner sign/permutation orbit caps in PG(9,3) (Neon's parity-code groups, rebuilt in capset/bridge/): Bridge[10,3,2]+S3xD10 (149 orbits) 1216; Bridge[10,3,4]+S3xS3 (134) 1216; b2+D10 (344) 1216; b2+S3 (624) 992 unseeded / 1216 seeded. Never > 1216 (=2432 affine).
- PG(7,3) 256-cap: verified (complete), but Neon REVIEW_PG73.md: FunSearch 512-cap is centrally symmetric, so 256 is an implicit corollary of FunSearch 2024 -> NOT a new result.
- RC2 exact MaxSAT on Bridge[10,3,4]+S3xS3 (134 orbits): timed out after 50 min, no bound (inconclusive).
