# A quantitative near-tie theorem for arbitrary minimal pairs

**Theorem.** With the same notation as [the general two-minimum facet theorem](MinimalFacetOdds.md), if 1999 e(P−u)≤2000 e(P−v), then Pr(v<u)>1/3. In particular, two distinct minima whose first-position counts differ by a factor at most 2000/1999 are **strictly** balanced. This is uniform in the ambient finite poset. The full 1/3–2/3 conjecture remains open.

This also gives an explicit finite bound on the number of minima in any hypothetical no-balance poset. Their first-position probabilities must form a strictly geometrically spaced sequence with successive ratios >2000/1999. Each is ≥1/n, since deletion of a minimum followed by legal insertion gives at most n positions per extension. The probabilities sum to one, so if there are m minima then

$$ \sum_{i=0}^{m-1}(2000/1999)^i\le n,$$

with strict inequality if m≥2. This is a simple quantitative route to logarithmic growth, not a novelty claim over the asymptotic large-minimum results of Aires–Kahn.

## Normalized wedge variables

Take a uniform point z of the order polytope of R=P−{v,u}. Let a be the smallest successor coordinate of v, b that of u, with cap 1 if there are no successors; c=min(a,b). Set F=E b, G=E a, M=E c. All three are positive (including the empty exterior case, with all caps 1). For fixed z the areas of the feasible wedges v<u and u<v are bc−c²/2 and ac−c²/2, respectively. Write A=E[bc−c²/2], B=E[ac−c²/2], S=E[c²]/2 and T=E[c(a−c)]. Then B=S+T and A≥S. The comparison probability is A/(A+B).

By the standard uniform simplex decomposition of the order polytope, F/G=e(P−v)/e(P−u). The first facet theorem gives B≤GM (and the symmetric upper bound A≤FM). Upper-level threshold events on the caps are coordinatewise lower bounds on the exterior polytope; the exact finite-box injections in that report, followed by grid limits, give positive association of their increasing threshold indicators. In particular for each t≥0,

$$E[b\,1_{c\ge t}]\ge F\Pr(c\ge t),\qquad E[bc]\ge FM.$$

The cap survival functions are log-concave: the set of (z,t) with z in the exterior order polytope and t below every relevant successor coordinate is convex; take its section volume as a function of t. This is the usual Brunn–Minkowski/Prékopa consequence, also valid for a cap identically 1.

## Two elementary consequences of log-concave survival

For any nonnegative random variable X with log-concave survival H(t)=Pr(X≥t), H(0)=1 and mean μ>0:

1. H(s+t)≤H(s)H(t). This follows by applying log-concavity from 0 to s+t at s and t and multiplying. Integrating over three nonnegative arguments gives E[X³]/6≤μ³, since the volume density of the sum of three nonnegative coordinates is t²/2.
2. 1−H(t)≤t/μ. If H(t)=0 or 1 this follows directly. Otherwise, for x≥t the log-concavity gives H(x)≤H(t)^(x/t), hence μ≤t+t H(t)/(−log H(t))≤t/(1−H(t)), using −log h≥1−h.

Apply the second to c. For t≥0,

$$E[(b-c)1_{c\ge t}]\ge F\Pr(c\ge t)-M\ge (F-M)-(F/M)t.$$

Integrate the nonnegative left side over all t and the lower bound over 0≤t≤M(F−M)/F. This proves

$$E[c(b-c)]\ge \frac{M(F-M)^2}{2F}.$$

Combining with E[bc]≥FM gives the refined lower wedge bound

$$A=\tfrac12 E[bc]+\tfrac12 E[c(b-c)]\ge \tfrac12 FM+\frac{M(F-M)^2}{4F}.$$

The first survival consequence and Cauchy–Schwarz give a complementary bound:

$$T^2=E[c(a-c)]^2\le E[c^2(a-c)]\,E[a-c]\le 6G^3(G-M).$$

Also M²≤2S by Jensen.

## Exact constants

Assume 1999G≤2000F. Split at M=29F/30.

* If M≤29F/30, the refined lower bound gives A≥(1801/3600)FM. Since B≤GM≤(2000/1999)FM and 2·1801·1999=7,200,398>7,200,000=3600·2000, one has B<2A.
* If M≥29F/30, then G≤1001F/1000 and 0≤G−M≤103F/3000. Hence T²≤[6·103·1001³/(3000·1000³)]F⁴. Meanwhile S²≥[841²/1800²]F⁴. The first rational coefficient is strictly less than the second. Thus T<S≤A and B=S+T<2A.

This proves Pr(v<u)>1/3 throughout the stated range. Apply the proof in both orientations for symmetric near ties. In a no-balance poset this excludes equality, even arbitrarily small relative gaps below the explicit threshold. It does not show arbitrary first-position ratios suffice for balanced pairs, nor that strongly preceding minimum deletion preserves existence.

## Verification and prior art

The rational moments of the cap variables can be scaled to natural integers: conditional on any full order of the exterior, the caps are fixed order statistics of independent uniform coordinates (and possibly the constant 1), all required moments are rational. Scale first moments by a common denominator L and areas/second moments by L². [NearTieMinima.lean](NearTieMinima.lean) kernel-checks the homogeneous rational inequality arithmetic, including exact low/high case split, no sorry/native_decide or extra axioms. The survival inequalities, integrations and identification of moments with the polytope are written proofs, not yet fully formalized. [near-tie-minima-replay.cjs](near-tie-minima-replay.cjs) independently enumerates 269,476 exact exterior extensions over 900 random posets of orders 2–10, integrates the order-statistic moment formulas exactly using BigInt, and checks 1,374 qualified comparisons (464 low, 910 high).

Actual live Google was successfully checked on 2026-12-06 using public research terms "poset linear extensions minimal elements first position probabilities one third two thirds", after the earlier local-browser problem. Related primary literature includes Marcel Wild [arXiv:1704.07708](https://arxiv.org/abs/1704.07708) on rank-probability computation, [Chan–Pak, Correlation inequalities for linear extensions](https://www.math.ucla.edu/~pak/papers/Correlation17.pdf), especially Theorems 1.1 and 1.8 on deletion and minimum-rank correlations, and [Aires–Kahn, arXiv:2509.11549v1](https://arxiv.org/pdf/2509.11549), Section 3 order polytope and Section 4 log-concavity/moment bounds, Theorem 1.5(a) on many minima. These are relevant predecessors, not identical statements of the wedge factorization or the explicitly near-tied first count comparison bound. This limited search does not establish priority or rule out other existing derivations. No proof text was sent to a search engine. The full conjecture remains open.

**Stronger bound:** [203/200 near-tie theorem](SharperNearTieMinima.md).
