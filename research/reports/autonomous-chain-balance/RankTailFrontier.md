# Discrete rank-gap frontier and exact Bernstein barrier

Partial progress on the full 1/3–2/3 conjecture, December 6, 2026. **Follow-up, Dec 7:** [DeletedPrefixHazards.md](DeletedPrefixHazards.md) proves the survival-ratio strengthening below via a fixed-deletion prefix coupling. The abstract coefficient-extraction barrier still stands; the original frontier report is preserved as historical context.

This develops the rank-level frontier of [IntegratedTailDominance.md](IntegratedTailDominance.md). It proves an exact reduction and a barrier to a stronger rank argument, not the stronger rank conjecture itself and not the full 1/3–2/3 conjecture.

## Rank mixture identity

For distinct minima v,u, let Q=P−{v,u}, m=|Q| and N=m+1. Choose a uniform random linear extension of Q. Let K be the rank of the first strict successor of u, J that of v, using N for a missing successor set. Put L=(K−J)_+. Conditional on this extension, the uniform order-polytope caps b and a are the K-th and J-th order statistics of m independent uniforms (with the endpoint 1). The gap d=(b−a)_+ is a sum of L consecutive spacings; its conditional law is Beta(L,N−L) with endpoint conventions for L=0,N. The cap b has conditional law Beta(K,N−K). This follows from the uniform Dirichlet law of all N elementary spacings; it applies even when J=K or a successor set is empty.

For X_k distributed as Beta(k,N−k), including k=0,N, there is the exact identity

    N E[(X_k−t)_+] = E[(k−Bin(N,t))_+],  0≤t≤1.

Proof: both sides vanish at t=1. Their derivatives are both −N P(Bin(N−1,t)<k), by the order-statistic survival formula and the binomial finite-difference derivative formula. For the latter, differentiating the binomial sum gives N E[g(Bin(N−1,t)+1)−g(Bin(N−1,t))] for g(i)=(k−i)_+. Hence the functions agree. The formula is elementary at the two endpoints k=0,N.

The proved continuous stop-loss theorem is therefore equivalent to nonnegativity on [0,1] of a specific Bernstein polynomial:

    B(t)=∑_{i=0}^N binom(N,i) t^i (1−t)^(N−i) D_i,
    D_i=E[L] E[(K−i)_+] − E[K] E[(L−i)_+].

In particular D_0=D_N=0 and D_1≥0 (derivative at zero). This gives the exact rank constraint

    E[L] ≤ E[K] P(J<K).

The second moment theorem also has the **raw-rank** form

    E[K] E[L²] ≤ E[L] E[K²],

because the Beta second moments use rising products k(k+1) and the linear contributions cancel.

## Stronger discrete frontier

A sufficient strengthening would be D_i≥0 at every integer i. Stronger still: the two-filter residual survival-ratio condition

    P(L≥i+1) P(K≥i) ≤ P(L≥i) P(K≥i+1),  i≥1.

If this holds, the ratio of L to K survival tails is nonincreasing wherever the denominator is positive (L≤K pointwise handles all zero tails). Weighted averaging with weights P(K≥i) shows that the suffix ratio ∑_{j>i}P(L≥j)/∑_{j>i}P(K≥j) is at most the overall ratio E[L]/E[K]. This is precisely D_i≥0. This implication is proved, but the proposed survival-ratio condition is NOT proved.

Another equivalent counting formulation of the stronger condition: put A(t)=∑_extensions min(J,(K−t)_+). This counts two labelled minima v<u inserted with rank difference t+1, for integer t≥0: choose one of the first J insertion slots for v, and u a fixed rank difference later, so its original exterior insertion gap is shifted by t. Then A(t−1)−A(t)=#(K≥t)−#(L≥t). The survival-ratio conjecture says this first difference divided by #(K≥t) is nondecreasing. It is a two-filter strengthening, not a consequence of merely applying Stanley log-concavity separately. The prefix inclusion coupling in [Virtanen, arXiv:2610.25227](https://arxiv.org/abs/2610.25227) is related; its extension to the required joint residual/other-first-hit comparison has not been established here. The [Chan–Pak correlation paper](https://www.math.ucla.edu/~pak/papers/Correlation13.pdf) is also relevant.

## Exact obstacle to coefficient extraction

Nonnegative B(t), even in both directions, does NOT give nonnegative D_i without additional poset structure. Take N=5 and the following abstract distribution of pairs (K,J), using total weight 9:

    (4,1):1, (2,2):2, (2,3):2, (2,1):2, (3,4):2.

This is an artificial rank mixture, not asserted realizable by a poset. All ranks lie in 1..N−1, both cap survival sequences and the minimum survival sequence are log-concave (unnormalized tails for i=1..5 respectively [9,9,3,1,0], [9,6,4,2,0], [9,6,2,0,0]). Even the induced continuous cap covariance is nonnegative: using E[ab|K,J]=min(K,J)(max(K,J)+1)/(N(N+1)), the cross-multiplied comparison is 5·9·69≥6·22·21.

Here the unnormalized sums of K,J,L,min(K,J) are 22,21,5,17. Multiply the D coefficients by 9² to clear denominators. They are

    [0,21,−2,5,0,0],

so the discrete coefficient assertion fails at i=2. Yet writing x=1−t, y=t, the associated nonnegative polynomial is

    y x² (105 x²−20xy+50y²)
      = y x² [10(x−y)²+95x²+40y²].

The reverse-direction coefficients (swap K,J) are [0,48,24,8,0,0], all nonnegative. Thus every continuous stop-loss and moment inequality in both directions holds in this rank relaxation, along with cap survival log-concavity and the continuous covariance check, but the integer stop-loss statement fails. This precisely rules out coefficientwise extraction from the continuous theorem alone or from the indicated supplementary constraints. It is not a counterexample to the stronger proposed poset inequality.

The naive higher-moment ablation has a second limitation. For p≥2, the proved inequality E[d^p]/E[d] ≤ E[b^p]/E[b], followed by the power mean inequality under d-size-biased measure, yields

    E[d²]/E[d] ≤ (E[b^p]/E[b])^(1/(p−1)).

The right side is itself nondecreasing in p, by the power mean inequality under b-size-biased measure. Hence this way of reducing higher moments to the original second-moment clone criterion never improves it. A genuine strengthening needs extra joint information or new discrete constraints.

## Reproducible evidence

`node rank-tail-frontier-replay.cjs` uses exact BigInt subset DP (completion counts, prefix counts, and first-v rank before first-u), no floating decisions. Every naturally ordered acyclic edge mask on 2..6 vertices is checked (including transitive-edge duplicates), plus two random families:

| family | fixtures | ordered min pairs | integer-stop-loss tests | survival-ratio tests |
|---|---:|---:|---:|---:|
| exhaustive | 33,866 | 85,964 | 512,974 | 341,046 |
| random DAG | 3,500 | 1,447 | 12,311 | 9,417 |
| separate-density filters | 20,000 | 20,000 | 180,046 | 140,046 |
| total | 57,366 | 107,411 | 705,331 | 490,509 |

No violation of either conjectured rank inequality was found. A separate literal DFS enumerated 474,782 full exterior extensions over 3,156 ordered minimum pairs, verifying both complete DP histograms exactly. These tests are exact but finite, not a proof. In the artificial rank mixture the exact forward and reverse coefficient lists are independently replayed.

`RankTailBarrier.lean` kernel-checks the two exact coefficient lists, strict discrete failure, rank support and homogeneous quadratic positivity on integers (hence on rationals by scaling; real polynomial positivity follows by continuity). Axioms printed are none for the exact coefficients/failure, and propext/Quot.sound for the arithmetic inequality. Full Beta/Dirichlet identity and the stronger rank condition are not Lean formalized. No novelty or full-resolution claim.
