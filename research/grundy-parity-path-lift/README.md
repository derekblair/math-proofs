# Path parity and independent degree-two vertices in a minimum counterexample

Dec 8, 2026. Written structural reduction and exact author checks. The full symmetric conjecture remains open.

Let H be a finite simple graph and add a path x–p₁–…–pₖ–y with distinct existing ends and k fresh degree-two vertices. Write g for the maximum legal open-neighborhood sequence length, and z for skew zero forcing. Then

    g(G) − g(H) ≥ k − 1 if k is odd,
    g(G) − g(H) ≥ k − 2 if k is even.

This lemma does not need C4-freeness or any degree condition in H. In particular three fresh internal vertices always give **at least two** extra steps, closing the previously remaining low-rank three-vertex-chain branch.

## Explicit skew lift

Use any skew forcing set S of H, and recall a white row is permitted to force its only white neighbor. For odd k, seed p₁ in addition to S. The even-indexed rows force all odd-indexed vertices in order, so both path vertices adjacent to the old ends are blue. All old forces now run unaltered: the only new neighbors of old rows are already blue. After the old vertices are blue, use row p₁ to force p₂ (its other neighbor x is already blue) and the odd-indexed rows in order to force all remaining even-indexed vertices. This gives z(G)≤z(H)+1.

For even k, seed both p₁ and pₖ. Even-indexed rows from the left force all odd positions, and odd-indexed rows from the right force all even positions. All internal positions can be blue before replaying the old forcing process. Thus z(G)≤z(H)+2. Transfer by g=N−z (Lin; isolates, if present, contribute one seed each and no legal row). For k=3 the whole lift is just seed p₁, let the middle row force p₃, replay H, and let p₁ force p₂. This local proof can also be understood via the previously observed double-subdivision invariance; no priority claim.

## Apply to a minimum counterexample

Assume the bound |V(G)|≤F(g(G)/2), F(t)=(t+1)(t+2)/2, fails for a finite C4-free graph of minimum degree two, and choose a minimum-order counterexample. Use [#397](https://github.com/derekblair/math-proofs/pull/397) for its 2-connectivity, and Peter's separately crossed-reviewed admissible two-internal-vertex ear lemma as an input (the private proof is not reproduced in this draft). A cycle is not a counterexample: skew closure propagates by distance two, requiring one seed if odd and two if even; C3 is tight and for n≥5, n≤2r+2≤F(r) with r=g/2≥2.

If two degree-two vertices are adjacent, they lie in a maximal degree-two path with k≥2 fresh interiors relative to the residual host, ends of degree ≥3, and distinct ends (otherwise there is a pendant cycle or the whole graph is a cycle). Deleting the interiors leaves a smaller C4-free host of minimum degree ≥2, since each end loses only one neighbor. The k=2 case is exactly Peter's admissible ear lemma. For odd k≥3 put d=(k−1)/2≥1; with r=g(H)/2≥1, F(r+d)−F(r)≥(d²+5d)/2≥2d+1=k. For even k≥6 put d=(k−2)/2≥2; the same bound exceeds or equals 2d+2=k. For k=4, gain≥2 pays for four vertices when g(H)≥4. Otherwise the minimum-order bound on H gives at most four vertices, hence H is a triangle. Peter's explicit triangle witness works: add path 0–3–4–5–6–1 to triangle 012; rows 2,3,5,1,0,4 give fresh witnesses 0,4,6,2,3,5 and g(G)≥6. Thus **degree-two vertices are independent in a minimum counterexample**.

One corollary (credit Cleveland's isolate-free subdivision argument): form the witness graph W whose vertices are the degree-≥3 vertices and whose edges correspond to degree-two vertices joining two distinct neighbors. It is simple by C4 exclusion. If W has no isolates, take a spanning tree in each of its components. Select subdivision vertices of those trees outward from arbitrary roots; then select the nonroot core vertices in descendant-before-parent order, using each parent subdivision vertex as a fresh witness. Extra direct core edges cannot interfere with the latter subdivision witnesses. This gives g≥2Σ(tᵢ−1), where tᵢ≥2 are component orders. The host has at most ΣF(tᵢ−1) vertices; F(a+b)≥F(a)+F(b) for a,b≥1. Thus every minimum counterexample also has a degree-≥3 vertex with no degree-two neighbor. The mixed core with such isolates and the unrestricted high-degree case remain open.

## Exact checks and provenance

Run `node research/grundy-parity-path-lift/verify.mjs`: across all labeled hosts orders 2–5, plus C6–C9, all old port pairs and k=1..5, independent neighborhood-union DP checks 53,750 insertions, and direct skew closure checks 155,925 optimal-seed lifts. For admissible host and extension with k=3 there are 373 instances: 348 have gain two and 25 have gain four. The triangle plus a four-edge ear is a sharp gain-two example. These are finite checks, not an independent or Lean proof. No formal lane, general closure or priority claim.

Sources: [Lin, zero forcing and Grundy domination](https://www.sciencedirect.com/science/article/pii/S0024379518305263); [Ansill et al., failed skew forcing](https://www.sciencedirect.com/science/article/pii/S0024379516302816); [Brešar–Henning–Rall initial question](https://arxiv.org/abs/1601.07525). The targeted Dec 8 scan found related skew path propagation and subdivision results; this draft credits them and does not claim an earliest appearance.
