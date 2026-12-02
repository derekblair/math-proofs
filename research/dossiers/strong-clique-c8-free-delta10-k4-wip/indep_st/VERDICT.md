# indep_st verdict (read only PROOF_K4D10.md + data; no code from search/, exterior/, lists/, lean/, PR clone; genc8 untouched)
1. Ladder (ladder.py, partitions.py): U2 = 20,23,26,30,33,36,39 (n=8..14) reproduced from the 3-case recursion (disconnected / cut vertex / delete deg<=3 vertex) with U2(<=6)=C(n,2), U2(7)=17.
   Dirac combination correct (2-connected, delta>=4, n>=8 => cycle >= min(n,8)>=8; =8 is C8, 9..n contradicts CH(n)).
   LADDER3: U(14)=42, U(15)=48 follow from e-floor(2e/n) <= U(n-1) starting at U2(13)=36 (needs CH(13)); U(13)=39 from U2(12)=33 (CH<=12).
   (0,7): partition maxima <=48 (single comp, 15 v) <50. (1,6): max 36<40. (2,5): max 30, equality only [5] on 11 v; only cut 6+6 reaches 30 (del gives 29) => K6.K6.
   NOTE: the numbers 20,23,..,39 are upper bounds, not tight (e.g. true max at n=8 is 19).
2. CH(9..13): own branching (ch.c), own lazy-SAT (cegar.py), and plain-geng exhaustive over all delta>=4 graphs for n=9,10 (g6filter.c): no C8-free graph with delta>=4 has a cycle of length 9..n. Positive control n=15 finds C8-free delta>=4 graphs for every L=9..15 (validated by networkx). CH(14) also holds in my search.
3. §T: n=8: none with >=20 edges; 2 with 19 (420+560 = 980 labelled, matches doc). n=9: exactly 71 dense-free C8-free graphs with >=20 edges (all connected; independent networkx filter agrees), exactly 3 admit an admissible pair (Hub': e=20,20,21), max P7-free set has <=4 vertices so no 8-set.
   GAP (wording): §T says "a 7-vertex path inside S"; the claim only holds if this means endpoints in S (as §J / the C8 x..x argument requires). Under the literal 'all 7 vertices in S' reading every one of the 71 graphs has a pair.
Not re-verified here: Lemma K7C, the cell needs (e(H-U)>=40/30), the Lean side.
