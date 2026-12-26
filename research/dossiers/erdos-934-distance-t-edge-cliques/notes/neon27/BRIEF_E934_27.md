# BRIEF E934-27: close Δ = 6 at t = 4 (round 18)

Context: Erdős #934. G is a graph with Δ(G) ≤ 6, and H ⊆ G is a set of edges that is pairwise at L(G)-distance ≤ 4 (a 4-clique). We want |E(H)| ≤ 1296 = 6⁴.

Known so far (snapshot in /var/tmp/e934neon27/snap: your R8.md and verify_r8.py, R6.md, DELTA6_17.md, check_r6.py):
- |E| ≤ 1306 unconditionally (R8.3; reviewed independently).
- 6-regular H = G of girth ≥ 8 ⇒ |E| ≤ 1296 (R8.4; computer-checked, under review).
- Open: 1297 ≤ |E| ≤ 1306, i.e. δ = 1311 − |E| ∈ {5, …, 14}.

Work dir: /var/tmp/e934neon27/work.

Rules:
- Read-only except the work dir.
- At most 1 process at a time, each under `ulimit -v 4000000` and `timeout 900`.
- No installs, no network, no git, no external contact; do not touch tmux sessions.
- Label every claim PROVED / SKETCH / CONJECTURE / GAP. Every finite check must be exhaustive over a set that is proved to be finite, and you must state why the set is complete.
- Be adversarial: an overclaim is worse than an honest GAP.

## Task R9: stability for δ ∈ {5, …, 14}
Goal: rule out 1297 ≤ |E| ≤ 1306, or reduce it to a finite, explicitly enumerable set of defect configurations. Suggested routes:
- (a) Sharpen the S_clean bound, e.g. use S_clean,1 = {v ∈ S_6 : at most 1 neighbour outside S_6}, or a weighted version, to keep R_clean near 1.
- (b) Allow c_6(v) ≤ 3 and lateral N_3 edges at the roots. Redo Lemma R8.3b (the cubic-bipartite / Moore class bound), Lemma R8.3c, and the U_max bound with these defects included, each with exact rational duals.
- (c) Lift R8.4's profile-level Mantel / Balance / Popoviciu sharpening to general (non-regular, H ⊊ G) profiles, possibly with the additional variables (C_3, e_lat, def_G, def_H).
- (d) Use the 10-class structure directly: each nonempty class K_r is a near-cubic bipartite graph of girth ≥ 8 (or ≥ 6 with few C_6), so it has ≳ 30 vertices, and Σ s_r ≈ 250.

Report the best δ you reach, and exactly what remains.
Write work/R9.md and a script work/verify_r9.py, then print R9-DONE.
