# BRIEF 37 (two tasks; write /workspace/e934_agy26/ANSWER_37.md). Do NOT run Lean/lake/pip/apt; read-only on the repo files.

## Task A: soundness review of the round-37 IP certificate verifier (most important)
Files (read them): /workspace/hp_934_pr/research/dossiers/erdos-934-distance-t-edge-cliques/scripts/lat2t/r37/vmodel37.py, verify37.py, prove37.py, cmp37.py; the original IP model /workspace/hp_934_pr/research/dossiers/erdos-934-distance-t-edge-cliques/scripts/lat2t/r27/gen27.py (header lists the facts A1-A4).
Context: a root v of a 6-regular girth-6 graph at n = 433 (t = 4, Delta = 6); N4 types (k,m,w,mode), f_x(i) <= 3, clique rule S(x) u S(x') = [6], N5 empty.
Questions, answer each with SOUND / GAP (and the exact line):
1. Is every row R1-R8 in vmodel37 a valid necessary condition for a real root with that profile (per root, no averaging)? In particular R2 (125 per branch with loss l_i), R3 (total loss 2cp2+6cp3+2e+lam2, 0 <= l_i <= cp2+2cp3+e), R7, R8c (C4-free bipartite bound |E| <= b + C(a,2)), the anchor rules, and the edge-pair rule (an & an' empty).
2. Are the finite upper bounds in model() implied by the rows and nonnegativity?
3. Is verify37.leaf_ok a correct Farkas test (including the integer-rounding variant when c is integral, and the sign handling for <= rows)?
4. Is the tree coverage complete (binary integer split; empty boxes), and is the anchor S6 reduction sound (the model is equivariant under relabelling branches)? Note the verifier checks every one of the 15^cp2 anchor tuples maps to a certified rep.
5. Is the verifier independent of the solver (it imports only vmodel37, json, gzip, fractions)? Anything the prover could do to fool it?
6. The profile data itself is taken from profiles37.json (exported from the enumeration pickles). Say what remains trusted.

## Task B (if time): brainstorm the stability step
Goal: reduce Delta = 6, t = 4, |E| in [1297, 1306] for NON-regular H or H a proper subgraph of G to the 6-regular H = G case (or kill directly). See /workspace/hp_934_pr/research/dossiers/erdos-934-distance-t-edge-cliques/notes/STABILITY.md and T_STABILITY.md, LOG rounds 17-18 in /workspace/hp_934_pr/research/dossiers/erdos-934-distance-t-edge-cliques/notes/BEYOND_2T.md. Give 2-3 concrete attack routes with the first lemma each needs; mark everything as UNVERIFIED.
