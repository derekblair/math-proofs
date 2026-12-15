# Quadratic Shannon leakage and linear guessing in an ideal additive-share model

Let V=F₂^d, N=2^d, S a classical secret, A an independent uniform old local share, R a hidden independent additive pad, and Y=S+A+R the fully revealed opposite share. The only other observation is the result of at most a classical Boolean tests of A, adaptively chosen from earlier classical results, Y and independent coins. Set k=min(2^a,N) and let λ be the maximum absolute nontrivial Walsh coefficient of the law of R. The tests may not observe R, working state or intermediate physical operations. Any quantum register E is correlated only through S; E is not used to choose the tests.

For uniform S the transcript T=(Y, coins, leaves) obeys
```
I(S;T | E) ≤ log₂(1 + λ²(k−1)).
```
If the prior has max_s P(S=s)≤τ/N, the right-hand side is log₂(1+τλ²(k−1)). For d=0 the secret is constant and the result is trivial.

**Proof.** Y is uniform independent of S and R by uniformity of A. Given Y=y and fixed coins, the tests partition A into at most k nonempty cells C_z, with q_z=|C_z|/N. Write g_z(s)=Pr(Z=z | S=s,Y=y,coins). Then g_z is a translate of the convolution of 1_{C_z} with R. Walsh transforms diagonalize this convolution, so by Parseval its mean under uniform S is q_z and its uniform variance is at most λ² q_z(1−q_z).

Compare the joint law of (S,Z) to P_S times q_z, with these y/coins fixed. Its chi-square divergence is ∑_z E_{P_S}[(g_z−q_z)^2]/q_z, at most τλ²∑_z(1−q_z)≤τλ²(k−1). The relative entropy to this reference is the mutual information plus D(P_Z||q), hence upper bounds the mutual information. Jensen on the likelihood ratio under the joint law gives D≤log₂(1+χ²). Averaging over y/coins, independent of S, yields the same bound. The CQ chain E−S−T implies I(E;T|S)=0 and I(S;T|E)=I(S;T)−I(E;T)≤I(S;T). This use of E does not allow arbitrary quantum query choices or adaptive quantum instruments.

**Sharp metric distinction.** Use k=2^a≤N balanced coset cells and R=(1−λ)Uniform+λδ₀. Conditioned on each s, the distinguished output has probability (1+(k−1)λ)/k and the others (1−λ)/k. For uniform S, χ²=(k−1)λ² exactly. Taylor expansion at λ=0 for fixed k gives mutual information (k−1)λ²/(2 ln 2)+O_k(λ³), so quadratic order in bias is tight. Yet the same classical experiment gives guessing amplification 1+(k−1)λ over the uniform prior. Thus a quadratic mutual-information guarantee does not imply a quadratic guessing guarantee.

The independent rational replay checks 1,645 synthetic partition/prior cases including the exact spike/coset equality. Lean verifies the scalar partitionwise divergence aggregation, not the analytic information-theory argument. See [Naor–Naor small bias](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/bias.pdf), [Polyanskiy–Wu data processing](https://arxiv.org/abs/1508.06025), and [relative entropy versus chi-square](https://pmc.ncbi.nlm.nih.gov/articles/PMC7848888/) for the classical mathematical context. The result is an ideal passive one-step metric comparison, not a KEM, a real-box attack, a hardware assurance, or an improvement to ML-KEM. No priority claim; direct Google exact-query access was unavailable.
