# Fourier positivity excludes the cubic-moment endpoint

**Written all-rank improvement, not Lean-verified or independently reviewed.** Every triangle-free binary Cayley graph has a half with at most (1247/60000) N² edges, improving the cubic bound N²/48 by N²/20000. This is still above N²/50. The aim here is to introduce a positivity constraint on the Fourier spectrum that is absent from its unrestricted moment problem, not to assert a sharp constant.

The [dense result](ALL-RANKS-DENSE-SLICE.md) handles degree density α>1/4. In the sparse regime let f be the sum-free generator indicator, use normalized Fourier coefficients aχ, and write −μ=min_nontrivial aχ. The exact half coefficient is (α−μ)/8. Suppose it is at least β₀=1247/60000.

By the trace-three bound the half coefficient is at most F(α)=α(1−2α)/(8(1−α)). This increases on [0,1/4], since its derivative has sign 1−4α+2α²>0. But F(31/125)=1953/94000<β₀. Therefore α>31/125 and `μ≥α²/(1−α)>163/2000`. The assumed half coefficient gives `μ≤α−8β₀<21/250`.

## Force six negative coefficients and use their joint zero coset

The nonnegative cubic deficit is
```
D = Σ_(χ≠1) aχ²(aχ+μ)
  = μ α(1−α)−α³.
```
Since `α−1/6 ≤ α²/(1−α)` on [0,1/4] by the product (1−3α)(1−4α)≥0, the bound on μ gives `D≤(8/20000)α(1−α)≤3/40000`.

Call a nontrivial character heavy if its coefficient is ≤−2/25. All other nontrivial coefficients have aχ+μ>3/2000, so their square sum is at most (3/40000)/(3/2000)=1/20. If there were at most five heavy coefficients, their square sum would be at most 5(21/250)². The two contributions add to less than α(1−α), contradicting Parseval. Pick six distinct heavy characters.

Let H be the span (in the dual group) of those six characters, so |H|≤64. The expectation of the nonnegative f on their common kernel is the sum of its Fourier coefficients in H. It is nonnegative. The trivial contribution is α≤1/4 and the six negatives contribute at most −12/25, so the positive coefficients in H have sum at least 23/100. There are at most 57 of them, so their square sum is at least (23/100)²/57 by Cauchy–Schwarz. Each positive coefficient contributes at least μ times its own square to D. Thus
```
D > (163/2000) (23/100)² / 57 > 3/40000,
```
contradiction. All rational comparisons can be checked by cross multiplication; no bound on the ambient rank is needed.

A stronger version would aggregate the kernel-positivity constraints for many spans at once while tracking how often a positive coefficient can lie in those spans. One span alone does not reach the conjectured 1/50 threshold. No novelty claim.
