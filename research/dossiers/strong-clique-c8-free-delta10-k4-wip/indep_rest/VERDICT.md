# indep_rest VERDICT (read only PROOF_K4D10.md, K4D11 §0, data files; no forbidden code read)
Legend: H = hand re-derived; C = independently computed (own code, indep_rest/ indep43/ indep_st/); X = not checked / depends on solver or unchecked checks/*.py.
| # | step | status |
|---|------|--------|
| 1 | Framework: Tutte-Berge U, |U|+T<=7, |C|<=C_in+sum n_x+e(H-U), n_x<=Delta-deg_U | H (K4D11 §0 text) |
| 1b | nu(H)<=7 (8 pairwise-linked disjoint C-edges force C8, any G) | C (nu_sat.py: m=7 SAT, m=8 UNSAT) |
| 2 | Cell list = 13 cells with 10u+EX(t)>49 | H + C (cells.py) |
| 2b | ex(8,9,10;C8)=22,24,27 unique extremal; 23,25,28 none | C (geng+own filter); n=11..13 values in indep_st ladder |
| 3 | Lemma K7C (HC of K7-M, edge-meets-K, 7(D-3)+|M| count) | H; C: k7c_paths.py (0 failures), k7c_sat.py D=7 all 9 M-classes: 29 UNSAT (m=8 external); M=empty: 28 SAT/29 UNSAT (tight) |
| 4 | Sharp lemma SL, K4P / K4P' | H; C: sl7.py ground truth 4300 real graphs, 0 violations |
| 5 | §C (4,2),(5,0) F>=C4 realizers; (3,3); (3,4)[2,2] | H for (4,2),(5,0),(3,3); (3,4)[2,2] only skimmed -> X(light) |
| 6 | §D (2,5) thresholds + K6.K6 | H (thresholds, split, K6.K6 C8) ; list "(11,>=30) = K6.K6" C via geng in indep_st |
| 7 | §M (7,0): 13 open vectors | C (w70.c reproduces 11,522,523 vectors, 13 open) |
| 8 | §M 5 classes hand closure | H (all 5 sound; doc glitches: class 5 bound garbled, class 1 A/B swapped) |
| 9 | §E (7,0) typecp / exact70 solver | X (superseded by §M hand closure) |
| 10 | §E (6,0) w6d, (6,1) bad2 -> K4P | X for w6d abstraction (not rebuilt); K4P step H |
| 11 | §E/§I (5,*) w5_d10, q52_reduce_d10, Lemma Q | §Q (5,2) 8 at-cap vectors C in indep43; q52_reduce_d10 / w5_d10 abstractions X |
| 12 | (4,3): wud (e_out<=11), cells43/QH/ext43/R1-R5/STAR/§P | ext43,R1-R5,STAR,§P,§Q: C (indep43, all 233 closed); wud e_out<=11 abstraction X; QH/qfilter43b closure of 1237 jobs X |
| 13 | §U Q-list completeness | H: the "atlas list" = ALL connected 6/7-vertex graphs with 12-17 edges (365 = 9+356 by geng) so completeness is trivial; §U search code X but redundant |
| 14 | (3,4): QH + Hub' + §T | C (indep_st t34.c) ; QH qfilter34 X (but Hub'/§T cover) |
| 15 | §S ladder, CH(9..13), (1,6),(0,7),(2,5) | H + C (indep_st) |
| 16 | cellmap (naive bound for all other cells) | C (cells.py same 13 cells) |
Remaining solver/unchecked-only dependencies: w6d (6,0)/(6,1) abstraction, w5_d10, q52_reduce_d10 (Lemma Q setting), wud (e_out<=11), qfilter43b/34 QH closures, typecp/cells34/cells43 jsonl (cross-checks only now), K7C external-vertex generality (SAT test is m=8 and Delta=7 only; hand proof is the real argument), (3,4)[2,2] hand argument.
Doc glitches: class-5 bound text garbled, class-1 A/B roles swapped (§M); §T "7-vertex path inside S" wording; §P R3 distinctness condition.
