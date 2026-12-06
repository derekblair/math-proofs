# D2B computational searches (run 2026-11-28 13:05-13:09 PST via run_low_d5.sh v5c tiny path, need=250, /tmp/d2b)
Scripts written by the D2B session (11:3x PST) and never run then (memory gate). Copies of scripts + raw outputs here; originals in /tmp/d2b.
- attack_step_counterexamples.py: rc 0. CCKP Obs 4.1 / Lemma 4.2 random strong-clique matchings m=3,4,5: all PASSED; Lemma 4.3
  stress test 2m=6 (1500 adversarial instances) and 2m=8 (400): all contain C_2m; ex(5,C6)=10, ex(6,C6)=11; |U|<=4 cases need Delta>=8..13.
- audit_d3_and_general_k.py: rc 0. General-k Delta0 table (k=3: Step3 Delta0=13); exact 34-graph |U|=5 enumeration at k=3:
  M1_safe and M1_unsafe: survivors to Delta=11 (4 tuples, all on G[U]=g20), 0 survivors at Delta=12; M2_safe: 0 survivors at Delta=7.
- search_k3_delta6_14.py (v1): CRASHED (AssertionError, its own self-check: greedy generator produced an H that was not a strong clique;
  v1 bridging rule incomplete). Not a counterexample.
- search_k3_delta6_14_v2.py (coordinator copy, 2-line fix: skip seeds whose H[U] is not a strong clique; accept a new vertex only if H stays
  a strong clique; all final asserts kept): rc 0. Delta=6..14: best found = 5*Delta-10 exactly (hairy K5, its sibling variant, and the
  5-vertex-cover local search all hit it; G3(t) lower). NO construction beats 5*Delta-10.
Status: heuristic/supporting evidence only (random search + finite enumeration); no counterexample to Lemma 4.3 or to the Delta>=11 target.
Not independently re-verified; not a claim. The analytic comments printed in the blow-up section are the script's own and unchecked.
