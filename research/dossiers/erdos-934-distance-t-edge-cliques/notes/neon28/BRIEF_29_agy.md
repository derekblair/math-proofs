# Round 29 brief: new structure for the residual families (Erdős #934, Δ = 6, t = 4, |E| = 1299, n = 433, girth 6, k = 4)

## Setting (same as round 26)
G is 6-regular with girth 6, and L(G)^4 is complete: any two edges have endpoints at distance ≤ 3.
- **Root v:** N1 = 6 and N2 = 30 (5 per branch). |N3| = 150 − C3 (C3 = cp2 + 2cp3) and |N4| = 246 + C3. N5 = ∅ at every root.
- **N3 data:** cp2 and cp3 count the N3 vertices with 2 or 3 parents. e is the number of lateral N3 edges. lam2 is the number of lateral edges at p=2 vertices.
- **N4 vertex x:** type (k, m, w, mode).
  - k = |S(x)|, where S(x) is the set of branches at distance 3 from x.
  - m = the number of N3-neighbours of x. N4-degree = 6 − m.
  - w = the number of geodesics to v, i.e. w = Σ_i f_x(i), where f_x(i) is the number of geodesics through branch i, with f ≤ 3.
  - mode 1: x is adjacent to a p=2 vertex.
  - "Free" types: (1,1,1), (2,2,2), (3,3,3), counted by n111, n222, n333.
- **Clique rule:** N4 edges xx' need S(x) ∪ S(x') = [6].

## Verified tools you can use
- **Lemma 24.1:** k_v(x) = m_x(v) and w is symmetric (type duality).
- **(★) Branch-Coverage**, your round-26 lemma, verified by me. With e(v) = 0, x ∈ N4, y ∈ N(x)∩N3 and i ∉ S(x):
  β_i(y) + Σ_{x''∈N(y)∩N4} f_{x''}(i) + Σ_{x'∈N(x)∩N4} f_{x'}(i) ≥ 5.
  - Its corollary (verified): at a cp=e=0, n111=0, (4,4,4)-only root, every y adjacent to a (2,2,2) has five (2,2,2) neighbours, so n222 ∈ {0} ∪ {15, 20, …}.
- **Global inequalities (verified):**
  - (7-LP): 4Σc7 ≥ ΣR, with R = Σ_x (6−m)(k−3).
  - (6-LP): 4Σc6 ≥ ΣXov, with c6 = cp2 + 3cp3 and Xov = Σ(w − k).
- **Per-root count IP (gen27).** It is checked by HiGHS and CP-SAT, and kills 250+ profiles. Its variables are class counts n_(type,S,f) and class-pair N4 edge counts. Its constraints:
  - branch identity Σ_c n_c f_c(i) + loss_i = 125;
  - clique-rule edges and N4-degrees 6 − m;
  - E(k,k') totals;
  - a KST bound for (2,2,2)–(4,4,4) pairs: e(V2_Q, V4_Q) ≤ b_Q + C(a_Q, 2);
  - cp2 anchors: mode-1 support contains the parent pair, no edges inside N(y_a), and each vertex has at most one neighbour in N(y_a).

## Survivors (feasible in the per-root IP, positive stage-1 margin, duality-alive). Two families:
**Family A: cp = e = 0, n111 = 0.** Types are (4,4,4) plus a few (3,4,4) [k=3, m=4: one branch has two N3-neighbours, f = (2,1,1), N4-degree 2], (2,4,4) [f = (2,2) or (3,1), N4-degree 2], (2,3,3), (3,5,5) and so on. n222 is between 3 and 6. Examples:
- n222=4: (2,4,4)×1, (3,4,4)×4, (4,4,4)×11.
- n222=6: (2,4,4)×1, (4,4,4)×17.
- n222=3: (3,4,4)×4, (4,4,4)×11.
- n222=4: (2,4,4)×4, (4,4,4)×12.
- n222=5: (3,4,4)×6, (4,4,4)×11 (unknown).
- e = 1 variants: n222=4: (2,4,4)×3, (4,4,4)×11.

**Family B: cp2 ≥ 1, e = 0.**
- cp2=2, n222=0: (3,2,3,1)×8, (3,4,4)×2. Also (3,2,3,1)×6, (3,3,4,1)×2; and (3,1,3,2)×1, (3,2,3,1)×6, (3,4,4)×2.
- cp2=1, n222=2: (2,4,4)×2, (3,2,3,1)×4, (4,4,4)×7.
- cp2=1, n222=0: (3,3,4,1)×4, (3,4,4)×3.
- P4 = cp2=1, n222=1: (3,3,4,1)×3, (3,4,4)×1, (4,3,4,1)×1, (4,4,4)×3.

## Ask
Find NEW, provable structure that kills Family A and/or Family B at a single root (best) or in mixtures (global linear inequalities across roots, like 7-LP and 6-LP). Ideas:
- (a) Extend the (★) corollary's case analysis to include non-clean neighbours ((3,4,4), (2,4,4) with an f = 2 branch), keeping the slack exact.
- (b) A parity or divisibility identity, like 5 | n222, for the (2,4,4)/(3,4,4) vertices. For example, look at the y ∈ N3 that carry the doubled branch.
- (c) L(G)^4 conditions on pairs we have not used yet: E12 vs E34 gave (★). What about E23 vs E34, or E23 vs E44?
- (d) Neighbour-root coupling: what profile must u_i have when v is in Family A? For example, e(u_i) and c6(u_i) are forced by v's data.

For every claim, give a complete proof that I can check line by line, and say exactly which hypotheses it uses. Put the answer in /workspace/e934_agy26/ANSWER_29.md. Prefer one or two fully proved statements over many sketches.
