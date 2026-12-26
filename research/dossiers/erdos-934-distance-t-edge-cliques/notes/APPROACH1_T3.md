# #934, approach 1 at t = 3 (edge-rooted, Faron–Postle style): assessment (DRAFT, unreviewed, 2026-12-05)

## What makes FP work at t = 2
FP root at an edge xy and look at H_1 = E_H(A_1, B). Every edge of H_1 must be adjacent to every vertex of N_H(y), so the
Ore-degree of H_1 in G_1 = G[V(H_1)] drops from σ to σ − d(y). This is a first-order reduction: d(y)/σ ≈ 1/2 at the extremum.
Induction on the bipartite piece with constant β then gives (1+β)/4.

## The t = 3 analogue
- Natural Ore-type parameter: s_3(e) = number of walks of length 2 leaving e = Σ_{z∈N(a)−b} deg z + Σ_{z∈N(b)−a} deg z ≤ 2ΔΔ'.
  For PG(2,q) incidence graphs (bipartite, t = 3), |E| ≈ Δ³ = (s_3/2)^{3/2}.
- The leftover configuration that carries the excess over Δ^t is, by Lemma O (STABILITY.md), the in-layer set I_v = E_H(A'_t).
  For I_v to stay a 3-clique one may delete N_{≤t−2}(v) but nothing more: a length-2 connection between level-3 vertices can pass through level 2.
  Measured exactly (approach1_probe.py), I_v is still a 3-clique in G_v = G[N_{≥2}(v)] for O4 and W. ✓
- The drop in s_3 for an in-layer edge ab is only w(a) + w(b) plus paths through R_2, ≈ Δ (the walks that go up to level 1), out of s_3 ≈ 2Δ²:
  - O4: 4/24 = 0.167;
  - W: 18/420 = 0.043;
  - generally ≈ 1/(2Δ) → 0.
- The same happens for the edge-rooted version. The constraint "within distance 2 of every edge yz, z ∈ N_H(y)" uses about Δ of the about 2Δ² length-2 walks of an edge: lower order.

**Verdict: DEAD END for the literal FP transfer at t ≥ 3.** The Ore-type reduction is O(1/Δ) relative, not first order, so an induction
on s_3 (or any parameter counting walks of length t − 1) gains nothing at leading order.

The only first-order trade-off visible locally is the degree split m(a) + q(a) ≤ j at level t (up-edges against in-layer edges). That is exactly what
CCJK's Claim 14 optimises, and it is tight (O4 attains the exact local maximum at Δ = 4, slack 0 in stab_audit).

## Isolating the (2t+1)-cycle contribution (done)
Lemma O: |E(H)| ≤ |T_{t,Δ}| + |I_v| ≤ Δ^t + |I_v| for every maximum-H-degree root v, where every edge of I_v closes a (2t+1)-closed walk through v.
Lemma S: near-extremality forces |I_v| ≥ (1/2 − O(ε))Δ^t, balanced as in S5–S7.
Exact data, one root (by symmetry, every root):

| graph | Δ | E/Δ³ | I_v/Δ³ | I_v/E |
|---|---|---|---|---|
| O4 | 4 | 1.0938 | 0.2812 | 0.257 |
| Witt W | 15 | 1.1244 | 0.2489 | 0.221 |
| PG(2,q), q = 2, 3, 5, 7 | q+1 | 0.78–0.89 | 0 | 0 |

Near-extremal would need I_v/Δ³ ≈ 0.5.

## Consequence for the plan
Any improvement of 3/2 at t ≥ 3 must use global, multi-root consistency (approach 2): from every maximum-degree root, about half of all edges
must be balanced in-layer edges (Lemma S). Consistency checks in ASSESSMENT.md (counting, C_{2t}, the closed-walk count
tr A^{2t+1} ≈ (3/4)Δ^{2t+1} matching an eigenvalue ≈ −Δ/2 of multiplicity about 2^{2t−1}) all pass, so the missing ingredient is structural.

## Independent AI review (neon/E934_1.md, 2026-12-05)
- It confirms the O(1/Δ) verdict.
- It notes the one first-order reduction: on the balanced in-layer part H' = I_v[B], Δ(H') ≤ (1/2+η)Δ while Δ(G) = Δ.
  That reduction does not suffice for a black-box induction on (Δ_G, Δ_H): a Δ/2-factor of KMP-type constructions keeps a strong 3-clique with about 0.562Δ³ > Δ³/2 edges. (Plausible; I have not re-checked the construction.)
- It proposes a multi-root route: type-clusters X ⊆ B(v) via S-sets, the C4 loss inside F3 at roots a ∈ X, and opposite-type up-edge counting. It is UNVERIFIED and sketchy; I record it as a lead only.
