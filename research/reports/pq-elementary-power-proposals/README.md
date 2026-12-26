# Constant-cost proposals for the constructive power-law sampler

This supplement implements the opposite-side density proposal used in the preceding single-crossing sampler. It eliminates the non-elementary inverse-CDF oracle. Both proposal routines have success probability at least 1/2 per attempt, uniformly over all distinct rates 0<a<b≤1, even when the rates are arbitrarily close.

Let f(x)=a x^(a−1), g(x)=b x^(b−1), c=(a/b)^(1/(b−a)) their crossing, d=b−a, and L=−log c. The desired left proposal has density proportional to f−g on (0,c), and the right one proportional to g−f on (c,1).

## Left proposal

Under the density f conditioned on (0,c), write x=c u^(1/a). Then u is uniform on (0,1) and the desired density in u is proportional to 1−u^r, where r=d/a.

* If r≥1, draw u uniformly and accept with probability 1−u^r. This has mean r/(1+r)≥1/2.
* If 0<r≤1, draw u=U₁U₂ for independent uniform draws. Its density is −log u. Accept with probability (1−u^r)/(−r log u), which is at most one because 1−exp(−z)≤z for z≥0. The total probability of acceptance is ∫₀¹(1−u^r)du/r=1/(1+r)≥1/2.

Return c u^(1/a) when accepted. In the second case using the product proposal avoids a loss proportional to the rate gap.

## Right proposal

Draw x from g conditioned on (c,1), using x=[c^b+(1−c^b)U]^(1/b). Put v=log(x/c)∈(0,L). The desired density differs from this proposal by the factor h(v)=1−exp(−d v). Accept with probability h(v)/h(L). By concavity of h and h(0)=0 this is at least v/L. The proposal density of v is proportional to exp(bv) on (0,L), so its mean is at least L/2: pair v and L−v, and the larger v carries no smaller density. Thus the acceptance probability is at least 1/2 here as well.

These are proposals for the earlier forward or Bayesian reverse kernel. After drawing one accepted opposite-side point, apply the earlier kernel's own acceptance coin once; rejection there means holding, not repeating that transfer. Equal rates still use identity, and a zero critical rate is treated as inactive.

## Runtime and exact random-bit interpretation

Counting elementary power/logarithm operations and independent uniform real draws as scalar operations, each opposite-side proposal now costs an absolute constant in expectation, independent of the rate gap. The conditional subset sampler therefore takes O(nk) expected scalar calls for these proposals and transfers, plus the prior costs for conditional-marginal queries and finite-alphabet transport preprocessing.

With finite rational spectra and rational conditional inclusion rates, the finite output can also be sampled exactly from fair random bits with almost-sure termination, without a bit-runtime bound. Generate each uniform real lazily from its bit expansion. Evaluate continuous formulas at progressively finer certified intervals, and refine a comparison until its sign is determined. Given a fixed positive-probability finite input, all internal ties still have probability zero: under the unconditional product input the relevant active values have continuous distributions, and a null event remains null after conditioning on a positive-probability input atom. Acceptance coins are independent of their thresholds and ties also have probability zero. Rate equalities and inactive coordinates are handled symbolically. Finite preprocessing is exact in principle; critical bin masses at rational rates are algebraic, so the finite majorization algorithm can compare them exactly. Each rejection loop terminates almost surely by its uniform acceptance bound. This argument does not claim a polynomial expected number of random bits or a numerical stability bound.

The written proof concerns abstract uniform-marginal selection; it is not a quantum measurement synthesis or a deployed cryptographic scheme. The replay checks acceptance values and constant bounds across extreme rate gaps. Lean checks the scalar probability inequalities, not the integrals or full stochastic process. No priority claim.
