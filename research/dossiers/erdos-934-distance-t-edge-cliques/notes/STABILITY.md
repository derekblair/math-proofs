# #934: a maximality-free version of the CCJK 3/2 bound, a stability lemma, and odd-cycle isolation
(DRAFT; 2026-12-05. Independent AI review neon/E934_1.md: core OK, two proof-step gaps in S5/S6 found and fixed (re-audited); not peer reviewed. Builds entirely on Cambie–Cames van Batenburg–de Joannis de Verclos–Kang (CCJK),
SIAM J. DM 36 (2022), Prop. 13 and Claim 14. New here: (i) the proof is redone directly for an arbitrary H
— no "take H maximal and replace edges inside N_i by pendant edges" step — with every loss kept as an explicit
nonnegative deficit; (ii) quantitative consequences (stability); (iii) the odd-cycle isolation bound.)

## Setting
- G is a simple graph with Δ(G) ≤ Δ, Δ ≥ 2, and t ≥ 2. Write Δ' = Δ − 1.
- H ⊆ G with E(H) ≠ ∅ a clique in L(G)^t. Equivalently, any two H-edges have endpoints at G-distance ≤ t − 1.
- All distances are in G. Fix v of maximum H-degree j and let u_1, …, u_j be its H-neighbours. Let D(x) = d(v,x) and N_m = {x : D(x) = m}.
- S(x) := {i : d(x, {v, u_i}) ≤ t − 1}.
  - Clique condition with the edges vu_i: for every H-edge ab, S(a) ∪ S(b) = [j].
  - If D(x) ≤ t − 1 then S(x) = [j]. If D(x) = t then S(x) = {i : d(u_i, x) = t − 1}. If D(x) ≥ t + 1 then S(x) = ∅.
  - Every H-edge lies in v's component.
- A_m := {x ∈ N_m : d(u_i, x) = m − 1 for some i} (A_0 = {v}, A_1 = {u_i}), and R_m := N_m ∖ A_m.
- w(u_i) = 1, and for x ∈ A_m with m ≥ 2, w(x) := Σ_{y ∈ N(x) ∩ A_{m−1}} w(y). This is the number of level-increasing paths from {u_i} to x.
- W_m := Σ_{x∈A_m} w(x). At level t:
  - A* := {a ∈ A_t : w(a) ≥ j} and A' := A_t ∖ A*;
  - m(a) := |N_H(a) ∩ A_{t−1}| and q(a) := |N_H(a) ∩ A'| for a ∈ A';
  - f(a) := (3w(a)/2 − m(a))/(j − m(a)).
- lat_m := |E_H(A_m)| and latG_m := |E_G(A_m)| for 1 ≤ m ≤ t − 1.

## Facts (each audited, see below)
F1. Every x ∈ A_m (m ≥ 1) has a neighbour in A_{m−1}, so w(x) ≥ 1. For m ≥ 1 there are no G-edges from A_m to R_{m+1}. (A_0 = {v} is adjacent to R_1.) Every r ∈ R_m (m ≥ 2) has a neighbour in R_{m−1}. Hence |R_m| ≤ (deg v − j)Δ'^{m−1}.
  (Proof: take a geodesic from u_i to x. Its predecessor y has d(u_i,y) = m − 2 and D(y) = m − 1. For x ∈ A_m and r ∈ N_{m+1}∩N(x), d(u_i,r) ≤ m forces r ∈ A_{m+1}.)
F2. For x ∈ A_t, w(x) ≥ |S(x)|, since each i ∈ S(x) gives a geodesic u_i→x, which is level-increasing.
F3. W_1 = j, and W_{m+1} ≤ Δ'W_m − 2·latG_m. A vertex y ∈ A_m has ≥ 1 up-neighbour and lat(y) lateral neighbours, so at most Δ' − lat(y) down-neighbours, and w(y) ≥ 1.
  Hence W_t ≤ jΔ'^{t−1} − 2Σ_m latG_m Δ'^{t−1−m}, and W_m ≤ jΔ'^{m−1}.
F4. Classification of H-edges (exhaustive). Each H-edge is in exactly one class, checked in this order:
  (a) it touches A*: at most j|A*| ≤ W(A*) such edges;
  (b) it touches R: count it at its minimum-level R-endpoint, which has level ≤ t − 1, among that vertex's non-chosen-up edges, giving at most Σ_{m=1}^{t−1}|R_m|Δ'. Justification:
    - R_t has no H-edges to R_t, R_{t+1}, A_{t−1} or A';
    - R_{t+1} vertices are H-adjacent only to A*;
    - the chosen up-edge of r ∈ R_m goes to R_{m−1}, or to v when m = 1, and vr ∉ E(H);
  (c) it joins A_{m−1} and A_m with m ≤ t − 1: at most W_m;
  (d) it lies inside A_m with m ≤ t − 1: lat_m;
  (e) it joins A_{t−1} and A': Σ_{A'} m(a);
  (f) it lies inside A': |E_H(A')|.
  No other edges exist: an endpoint at level ≥ t + 1 forces the other endpoint into A*.
F5. (CCJK Claim 14, exact form.) For an H-edge a_1a_2 ⊆ A' with x = w(a_1), y = w(a_2), m = m(a_1), n = m(a_2):
  2(j−m)(j−n)(f(a_1)+f(a_2)−1) = (2j−x−y)(x+y−j) + (x−y)² + y(x−m) + x(y−n) + 2(x−m)(y−n) =: Q̂ ≥ 0.
  This uses j ≤ x+y < 2j (from F2 and the clique condition), 0 ≤ m ≤ x < j and 0 ≤ n ≤ y < j. The case m = 0 is allowed.

## Master inequality
Let δ_q := Σ_{A'}(j − m − q)f ≥ 0 (because q ≤ j − m and f ≥ 0), δ_e := Σ_{a_1a_2∈E_H(A')}(f(a_1)+f(a_2)−1) ≥ 0, and δ_* := Σ_{A*}(3w/2 − j) ≥ W(A*)/2. Then

  |E(H)| ≤ L(j) − Def,  where  L(j) := (Δ−j)Σ_{m=1}^{t−1}Δ'^m + jΣ_{m=1}^{t−1}Δ'^{m−1} + (3/2)jΔ'^{t−1}
  and Def := (3/2)(jΔ'^{t−1} − W_t) − Σ_m lat_m + δ_q + δ_e + δ_*  ≥  (jΔ'^{t−1} − W_t) + δ_q + δ_e + δ_*.

Proof:
- By F4, |E(H)| ≤ j|A*| + Σ|R_m|Δ' + Σ_{m<t}W_m + Σ lat_m + Σ_{A'}m + |E_H(A')|.
- Next, |E_H(A')| = Σ_{edges}(f_1+f_2) − δ_e = Σ_{A'} q f − δ_e, and m + qf = (3/2)w − (j−m−q)f.
- Also j|A*| = (3/2)W(A*) − δ_*. Together with F1 and F3 this gives the inequality.
- The lower bound on Def uses Σ lat_m ≤ Σ latG_m ≤ (jΔ'^{t−1} − W_t)/2.
- We have L(Δ) = |T_{t,Δ}| + (1/2)ΔΔ'^{t−1} ≤ (3/2)|T_{t,Δ}| ≤ (3/2)Δ^t, where |T_{t,Δ}| = ΔΣ_{m=0}^{t−1}Δ'^m ≤ Δ^t. The last step holds because, writing Δ = Δ'+1, the binomial coefficients satisfy C(t,k) ≥ 2 for 1 ≤ k ≤ t − 1.
- Finally, L(Δ) − L(j) = (Δ−j)(Δ'^{t−1}/2 + 1). ∎

This is CCJK's Theorem 8 (ω(L(G)^t) ≤ (3/2)Δ^t), re-proved without the maximality reduction and with every loss kept.

## Stability lemma
**Lemma S.** Suppose |E(H)| ≥ (3/2 − ε)Δ^t with ε > 0. Then, for every vertex v of maximum H-degree:
- (S1) (Δ − j)(Δ'^{t−1}/2 + 1) + (jΔ'^{t−1} − W_t) + δ_q + δ_e + δ_* ≤ εΔ^t. In particular:
  - j ≥ Δ − 2εΔ^t/Δ'^{t−1};
  - W_t ≥ jΔ'^{t−1} − εΔ^t;
  - W(A*) ≤ 2εΔ^t;
  - Σ_m lat_m ≤ εΔ^t/2.
- (S2) Σ_{a∈A'}(j − m(a) − q(a))·w(a) ≤ 2jεΔ^t. (Use f ≥ w/(2j).)
- (S3) Σ_{a_1a_2∈E_H(A')} Q(a_1,a_2) ≤ 2j²εΔ^t, where Q := (2j−x−y)(x+y−j) + (x−y)² + y(x−m) + x(y−n) ≤ Q̂. (Use (j−m)(j−n) ≤ j².)
- (S4) |E_H(A')| ≥ |E(H)| − |T_{t,Δ}| ≥ (1/2 − ε)Δ^t for all Δ ≥ 2. This follows from Lemma O below.
  (An earlier, weaker derivation subtracted the F4 classes one by one. Its constant was wrong for Δ ≤ 5; this was spotted by the independent AI review E934-1.)
- (S5) Balanced edges. Fix η ∈ (0, 1/10]. Call an edge a_1a_2 ∈ E_H(A') *balanced* if both endpoints satisfy w, m ∈ [(1/2−η)j, (1/2+η)j]. Then
  #unbalanced ≤ 2εΔ^t/η² + 2.5η·jΔ'^{t−1}.
  Proof:
  - If Q ≤ η²j², then min(2j−x−y, x+y−j) ≤ ηj, |x−y| ≤ ηj, and y(x−m), x(y−n) ≤ η²j².
  - Branch x + y ≤ (1+η)j: then x, y ∈ [(1−η)j/2, (1+2η)j/2], and x − m ≤ η²j²/y ≤ 3η²j, so m ≥ (1/2 − η)j.
  - Branch x + y ≥ (2−η)j: then x, y ≥ (1−η)j and m, n ≥ (1−2η)j. Both endpoints lie in B_2 := {a ∈ A' : m(a) ≥ (1−2η)j}. Every a ∈ B_2 has q(a) ≤ j − m(a) ≤ 2ηj and w(a) ≥ m(a) ≥ (1−2η)j, so |B_2| ≤ W_t/((1−2η)j).
    Hence there are at most Σ_{a∈B_2} q(a) ≤ 2ηW_t/(1−2η) ≤ 2.5ηjΔ'^{t−1} such edges. (Corrected: the first version summed over {w ≥ (1−2η)j}, where q ≤ 2ηj can fail. Gap found by E934-1.)
  - Edges with Q > η²j² number at most 2εΔ^t/η² by S3. ∎
- (S6) Mass on balanced vertices. Let B be the set of endpoints of balanced edges. For a ∈ B, q(a) ≤ j − m(a) ≤ (1/2+η)j, and w(a) ≥ (1/2−η)j. Hence
  W(B) ≥ 2(1−4η)·#balanced ≥ (1−4η)(1 − 2ε − 4ε/η² − 5η)Δ^t, using S4 (from Lemma O) and S5, valid for all Δ ≥ 2.
  So W(A_t ∖ B) ≤ W_t − W(B) = O(η + ε/η²)Δ^t. Also W(B)/((1/2+η)j) ≤ |B| ≤ W_t/((1/2−η)j) ≤ 2Δ'^{t−1}/(1−2η).
- (S7) Geometry of a balanced edge a_1a_2:
  - |S(a_i)| ≥ (1/2−η)j and |S(a_1) ∩ S(a_2)| ≤ 2ηj, so the endpoints see almost complementary halves of N_H(v).
  - At least (1/2 − 3η)j of each endpoint's H-up-neighbours b have w(b) = 1, i.e. a unique level-increasing path from N_H(v), so their ancestry is a tree.
  - If b_1 (an up-neighbour of a_1) and b_2 (an up-neighbour of a_2) both have w = 1, with distinct path origins u_{i_1} ≠ u_{i_2}, then the two unique paths are vertex-disjoint. (w is monotone along level-increasing paths, so a shared vertex would have w ≥ 2.) Hence v–…–b_1–a_1–a_2–b_2–…–v is a genuine C_{2t+1}.
    The number of such pairs is ≥ ((1/2 − 3η)j)² − Σ_i n_1(i)n_2(i), where n_k(i) counts w = 1 up-neighbours of a_k with origin u_i. I have NOT bounded the subtracted term sharply, so I make no quantitative cycle-count claim.

With η = ε^{1/3}, every error term is O(ε^{1/3})Δ^t. Informally: seen from every maximum-degree vertex, a near-extremal configuration looks like the distance-regular pattern {Δ, Δ−1, …, Δ−1; 1, …, 1, Δ/2}, up to o(1) mass.

**What is NOT proved.** Global statements, such as H nearly Δ-regular or n ≈ 3Δ^{t−1}, are not proved. The lemma is per root, and needs v to have maximum H-degree.

## Odd-cycle isolation (corollary of the accounting)
**Lemma O.** For every root v of maximum H-degree, |E(H)| ≤ |T_{t,Δ}| + |E_H(A'_t(v))| ≤ Δ^t + |I_v|. Here I_v := E_H(A'_t) consists of edges ab with D(a) = D(b) = t, and each closes a closed walk of length 2t+1 through v.
- Proof: in F4, Σ_{A'}m + j|A*| ≤ W_t. Also Σ_{m<t}W_m + Σ lat_m + W_t ≤ jΣ_{m=1}^{t}Δ'^{m−1}, by F3 (each lateral edge costs ≥ 2 in W_t). Finally (Δ−j)Σ_{m≥1}Δ'^m + jΣ_{m=1}^tΔ'^{m−1} is increasing in j, with value |T_{t,Δ}| at j = Δ.
- So the whole excess over Δ^t is in-layer (C_{2t+1}-type) edges. Lemma S says that near-extremality forces |I_v| ≥ (1/2 − O(ε))Δ^t for every maximum-degree root.
- If G has no odd cycle of length ≤ 2t+1, then I_v = ∅. CCJK's Theorem 10 is stronger here, since it only needs C_{2t+1}-free.

## Audits (brute force and an independent second checker)
- **stab_audit.py** (exact Fractions). For every maximum-H-degree root it asserts:
  - every fact F1–F5;
  - the exhaustive classification;
  - the w-propagation with lateral loss;
  - the Claim-14 identity edge by edge;
  - the master inequality with both Def and Def2;
  - L(Δ) ≤ (3/2)Δ^t and L(Δ) − L(j);
  - Lemma O;
  - the consequences S1–S3.
  Instances: O4 = KG(7,3), the truncated Witt graph (506 vertices, built from the extended Golay code; 3795 edges; L(G)^3 complete), PG(2,q) incidence graphs for q = 2, 3, 5, and stab_random.py (random G with n ≤ 26, Δ ≤ 6, t ∈ {2,3,4}, greedy maximal t-cliques, random H-subsets, O4/PG with deleted H-edges).
  Result: about 55,000 (instance, root) audits (seeds 1–7), NO VIOLATION. The master inequality is tight (slack 0) on O4, W and PG.
- **stab_check2.py.** Independent code path: Floyd–Warshall distances, w by explicit DFS enumeration of level-increasing paths, classification recomputed from scratch. It checks S1's inequality ((Δ−j)(…) + (jΔ'^{t−1} − W_t) + δ_q + δ_e + δ_* ≤ L(Δ) − |E|) and f_1 + f_2 ≥ 1 on O4, PG(2,2), PG(2,3) and 1500 random instances: NO VIOLATION.

## Adversarial self-check
- **No maximality used.** CCJK's Claim 12, which states that there are no H-edges inside N_i for i ≤ t − 1, holds only after modifying H. Here lateral H-edges at levels < t are allowed and charged through F3: each costs ≥ 3Δ'^{t−1−m} − 1 ≥ 2 in the bound.
- **R-edge counting.** The chosen up-edge argument needs the up-neighbour of r ∈ R_m to lie in R_{m−1}, or to be v when m = 1. It can't lie in A_{m−1}, by F1. For m = 1, vr ∉ E(H) because r ∉ N_H(v). For R_t: S(r) = ∅, so an H-edge rb needs S(b) = [j], i.e. b at level ≤ t − 1 (then b ∈ R_{t−1}, since A_{t−1}→R_t is impossible) or b ∈ A_t with |S(b)| = j (then w(b) ≥ j and b ∈ A*). ✓
- **Edges at A***: these are counted first, at most deg_H ≤ j each, which needs v of maximum H-degree. ✓ (This is where max-degree matters, together with q ≤ j − m.)
- **f well-defined:** m ≤ w < j on A'. f ≥ 0 since m ≤ w. Claim 14 is valid for m = 0. Its proof minimises in m with coefficient −3y + 2n < 0 and needs x + y ≤ 2j. ✓
- **Distances** are in G throughout. Only G's maximum degree enters. Simple graphs are assumed (CCJK allow multigraphs; not needed).
- **Constants in S4–S6** are explicit and hold for all Δ ≥ 2 and η ≤ 1/10 (after the E934-1 corrections).
- **Novelty.** The 3/2 bound and Claim 14 are CCJK's. The direct proof, the explicit deficits, and the stability and odd-cycle statements are, as far as I found (5 Dec 2026), not written down. They are routine extensions and should be presented as such.
