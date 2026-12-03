# indep_rest VERDICT2 (closing the X rows). Isolation kept: read only PROOF_K4D10.md, K4D11 §0, json/jsonl data (compared AFTER computing mine).
Scripts: w56/abs.py (plain weight-8/SDR abstraction, any |U|), w56/ext.py (+SL, triple pigeonhole, G-edge detours), w56/k4p.py;
qh/qh43.py, qh/cmp43.py (QH + (4,3) abstraction + job comparison), qh/qh34.py, qh/qh34run.py ((3,4) QH), cells.py.
## Results
- (6,0): plain abstraction bad = 0 for e_out=0..2 (all 156 G[U]).            [doc: bad 0]  MATCH
- (6,1): bad only at e_out=3: G[U]=K4+2K1, n=(7,7,7,7,3,10)  (2 labelled vectors, 1 orbit). [doc: bad 2] MATCH. K4P closes (v isolated with n=10: R_t >= 5 for all four K4 vertices, sum 20 > 10).
- (5,0),(5,1): e_out<=5 bad 0. (5,2): e_out=6: 1 vector (K4+K1, (7,7,7,7,10)); e_out=7: 7 labelled vectors = 5 (K4+K1) + K4+pendant at cap + K_{2,3}+edge at cap. Total 8 labelled. [doc: w5_d10 bad 8] MATCH.
  K4+K1 ones closed by K4P (R>=min-2: 5,5,5,5 or 4,5,5,5; sum 19..20 > cap_v=10); the two at-cap classes = §Q (closed in indep43).
- (5,2) e_out 8..10 ("Lemma-Q setting"): plain abstraction leaves 11/26/66 orbits, U-only ext leaves 8/19/43, + K4P leaves 4/13/34 orbits (e_out=8/9/10).
  Closing them needs a Q-aware lemma (Lemma Q) that K4D10 only cites ("q52_reduce_d10 bad 0"); its statement lives in K4D11 §9 which is outside my allowed reading. => NOT re-derived. DOC GAP + still X.
- (4,3) wud: e_out<=11: bad 0 (e_out=10: 1 G[U] class, 11: 2 classes, all closed by 4-cycle-in-F SDR).  MATCH.
- QH (4,3): Mreq(e=12..17)=10,9,8,8,7,7 MATCH; QH-closed C7 jobs = 1237 EXACT (multiset by (e, G[U]) equal to qfilter43b.json 'closed'); open C7 = 201 EXACT as multiset; plus 26 six-vertex-Q jobs and 6 disconnected 8-vertex jobs (K5+K3 x4, K5+P3, K5-e+K3) = 233 open total, and 1237+233=1470. DOC WORDING: "1,237 of the 1,470 (7-vertex Q)" is imprecise: 1,470 includes the 32 non-7-vertex-connected jobs; 7-vertex jobs with >=1 bad vector are 1,438.
- QH (3,4): regenerated the 71 nine-vertex Q (geng -c 9 20:24, C8-free, Delta<=10, no 7-set with >=18 edges; e=20:64, 21:6, 22:1) + 10 (K7-4)+K3; computed A(Q) and admissible-pair existence: multiset of (e,A,admissible,closed) EXACTLY equals qfilter34.json: 78 closed, 3 with admissible pair = Hub graphs (A=4).
- Hub' lemma hand re-derived: (i) any two leaves joined by L h L h L h L (<=1 missing hub-leaf edge); (ii) cover forces all 3 hubs; (iii) spare 6/7/8; with n_x>=9 (slack e_Q-20-e_U<=1) the counts h_x=0 -> >=24, h_x=1 -> >=17, h_x=2 -> >=10, all h_x=3 -> 9 hub-U edges, all > spare<=8. SOUND (my bound is stronger than doc's, and avoids the doc's overlap subtlety: counted per single x).
- §C (3,4)[2,2] hand: e_out>=20 forces K5,K5 and e(G[U])=0; strong-cliqueness => bipartite cross graph has no 2x2 hole => has a 2-matching ac,bd (a != b in Q1, c != d in Q2) [else B is a star and a pair from Q1-minus-centre vs any pair of Q2 has no linking edge]; C8 = a p1 p2 p3 b d r c a (5-vertex Hamilton path of K5 + 3-vertex path of K5'). SOUND.
- Lemma QH hand re-derived: (a) P7-free neighbourhoods; (b) cover + P7-free pair + no 6-path pair p!=p'; downward closure of the abstraction. SOUND. SL proof re-derived for outside = Q∪W (A,B disjoint since a∉N(y), b∈N(y)).
- §U: the 365-graph list = ALL connected 6/7-vertex graphs with 12..17 edges (geng count 9+356), so completeness is trivial; the §U search is unnecessary.
## Remaining X
 * Lemma Q / q52_reduce_d10 ((5,2), 5-vertex Q with 8..10 C-edges): statement not in K4D10, not re-derived. 
