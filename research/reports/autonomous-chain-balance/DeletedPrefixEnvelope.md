# A pointwise stronger exact balance certificate from deleted-prefix hazards

December 7, 2026. This applies the all-poset scaled first-hit hazard theorem in [DeletedPrefixHazards.md](DeletedPrefixHazards.md) to the 1/3–2/3 program. It strictly strengthens the earlier second-moment clone test on some posets and is never weaker. The full conjecture remains open.

## Rank envelope

For exterior Q=P−{v,u} on m=n−2 vertices, K,J are first strict-successor ranks of u,v in a uniform extension (sentinel N=m+1 if there are no successors), L=(K−J)_+, M=min(K,J), D=e(Q). Write H_i=P(K≥i). Suppose first U is nonempty and m≥2. Define a deterministic envelope from the **single marginal law of K**:

    G_1 = 1,
    G_{i+1} = G_i max(0, [(m−i+1) H_{i+1}/H_i − 1]/(m−i)),
      for i=1,...,m−2 with H_i>0;
    G_j=0 when H_j=0 or j>m−1.

If a factor is zero, all later G vanish. Put S_1=∑ G_i, S_2=∑ (2i−1)G_i, r=S_2/S_1. From the scaled rank-gap hazard theorem, as long as L has nonzero survival,

    P(L≥i+1)/P(L≥i) ≤ [(m−i+1)H_{i+1}/H_i−1]/(m−i).

A negative right-hand factor means survival of L at i is impossible. Thus P(L≥i)/G_i is nonincreasing wherever G_i>0, and P(L≥i)=0 at any vanished G_i. Taking weighted means of the increasing sequence 2i−1 yields

    E[L²] ≤ r E[L].                                (1)

The one-line averaging argument: when weights G_i are positive and ratios w_i/G_i decrease, the difference between the G-weighted and w-weighted average of an increasing f_i is a sum over i<j of G_i G_j times (w_i/G_i−w_j/G_j)(f_j−f_i)≥0. Here w_i=P(L≥i), ∑ w_i=E L and ∑(2i−1)w_i=E L². If E L=0 the claim is automatic.

The same comparison between G_i and H_i shows r≤E[K²]/E[K], since each envelope ratio is at most H_{i+1}/H_i and the envelope truncates at m−1. If U is empty, K=N deterministically, use r=m (since L≤m), again r≤E[K²]/E[K]. If m≤1 with U nonempty then L=0 and we may use r=0. This covers all boundary cases.

## The new exact certificate

A=e(P+v<u), B=e(P+u<v) as in VarianceFacetOdds.md. Inserting the two labelled minima into an exterior linear extension gives exactly

    2A/D = E[K(K+1)] − E[L(L+1)].

For each extension this is the triangular number difference for the available upper and overlap slots: ∑_{s=1}^{min(K,J)} (K−s+1) = [K(K+1)−L(L+1)]/2.

Hence (1) gives

    2A/D ≥ E[K(K+1)] − (r+1) E[L].                (2)

The existing upper-wedge inequality (MinimalFacetOdds.md) is B/D≤(n/(n−1)) E[J] E[M]. Thus a new sufficient test for B<2A is the strictly checkable rational inequality

    (n−1) [E[K(K+1)] − (r+1)(E[K]−E[M])]
      > n E[J] E[M].                              (3)

It never weakens the preceding clone criterion (n−1)E[K(K+1)]>n E[K] E[J]. Indeed r+1≤E[K(K+1)]/E[K]; substitution into (2) yields the former lower bound E[M]E[K(K+1)]/E[K]. All inputs in (3) are rank marginals/first-hit means; it does not require counting A or B directly. In particular r uses only the K marginal and its exact scaled survival probabilities.

## Exact ablation

`node deleted-prefix-envelope-replay.cjs` independently evaluates the rank histograms by exact subset DP, then checks the rational envelope and both sufficient conditions using BigInt cross products. 10,000 random naturally ordered DAG fixtures of order 3..11, 74,558 ordered minimum pairs:

- Existing clone criterion: 29,032 strict certificates.
- New hazard-envelope criterion: 29,553 strict certificates.
- **521 additional** ordered pairs certified, all with E[J]>E[K] (the harder direction) and all outside the prior one-sided 41/40 window.
- Stronger lower bound in 26,460 cases. No former certificate lost and no false strict certificate relative to the exact wedge counts.

An explicit n=11 example (zero-indexed vertices; predecessor masks [0,0,0,0,2,4,2,0,0,256,0], v=2, u=1) has D=181440, Ksum=604800, Jsum=907200, Lsum=151200, Msum=453600 and r=4. Exact doubled wedge counts A2=2661120, B2=3991680. The mean ratio E[J]/E[K]=3/2 lies well beyond 41/40. The old certificate fails while (3) verifies B<2A. These are algebraic count fingerprints, not a new solved conjecture.

The global hazard theorem remains a written proof with local Lean arithmetic support. This corollary is exact written mathematics with an exact integer/rational replay; no claim of full Lean formalization or novelty. The crucial gain comes from the finite-size rank factor, not the earlier continuous moment hierarchy.
