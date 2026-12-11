# Erdős's sparse-half bound for all binary Cayley graphs

**Written proof, not yet Lean-verified or independently reviewed.** Every triangle-free Cayley graph on a binary vector space with N vertices has a half spanning at most `((3−√3)/64) N²` edges. In particular it satisfies the N²/50 inequality of Erdős #128. This resolves the binary Cayley case, not Erdős #128 for general triangle-free graphs. The dense case uses published cap theorems; the low-density argument below adds two local Fourier identities.

The generating set S⊆F₂^r is sum-free. Write f=1_S, α=E f, and x_u for its normalized real Fourier coefficients, indexed by u in the dual binary group. Thus x_0=α. If S is empty the conclusion is immediate. Otherwise the minimum nontrivial coefficient is −μ<0. The [exact balanced-half calculation](PROOF.md) gives the optimum edge fraction (α−μ)/8. The [published-structure deduction for density α>1/4](ALL-RANKS-DENSE-SLICE.md) gives the stronger bound 1/64 in that range, so below assume α≤1/4.

## Pair the Fourier identities at the minimum frequency

Pick h≠0 with x_h=−μ. The pointwise identities f²=f and f(f*f)=0 hold, with convolution normalized by group size. The second holds because for v∈S no two elements of S sum to v. Fourier transforming these identities at h, then removing the u=0,h terms, gives
```
Σ_(u≠0,h) x_u x_(u+h) = −μ(1−2α)
Σ_(u≠0,h) x_u x_(u+h)^2 = α μ(α−μ).
```
Translation by h partitions the remaining frequencies into unordered pairs. For a pair write x=x_u, y=x_(u+h). The sum of xy(x+y+μ) over these pairs is therefore
```
α μ(α−μ) − μ²(1−2α)/2 = μ(α²−μ/2).
```

For every such pair x,y≥−μ. Pointwise,
```
xy(x+y+μ) ≤ x²(x+μ)+y²(y+μ).
```
Indeed:
* For opposite signs the left side is nonpositive, since x+y+μ≥0, and both right-hand terms are nonnegative.
* For x,y≥0 the right minus left is (x+y)(x−y)²+μ(x²+y²−xy)≥0.
* For x=−a,y=−b with a,b≥0, the left side is ab(μ−a−b). If a+b≥μ this is nonpositive. Otherwise use ab≤(a²+b²)/2 and bound μ−a−b by each of μ−a and μ−b separately.

Summing the upper bound charges each nontrivial frequency once (the omitted minimum frequency has zero charge). Parseval and the sum-free cubic identity give the exact charge:
```
Σ_(u≠0) x_u²(x_u+μ) = μ α(1−α)−α³.
```
Comparison yields the dimension-free inequality
```
μ²/2 + μ α(1−2α) − α³ ≥ 0.
```

## Finish the half bound

The positive root yields `μ ≥ α(√(1−2α+4α²)−1+2α)`. Thus
```
(α−μ)/8 ≤ α(2−2α−√(1−2α+4α²))/8.
```
This is increasing for 0≤α≤1/4. Set R=1−2α+4α²: R≤1 and R′≤0 in this range, so the derivative of the numerator is 2−4α−√R−α R′/(2√R)≥0. At α=1/4 the bound is (3−√3)/64. It is less than 1/50 since (43/25)²<3. The dense bound 1/64 is smaller still.

The [finite exact replay](check-paired-fourier-inequality.mjs) checks the pointwise inequality and the two Fourier identities on small sum-free sets. It is a check, not the proof or a Lean compilation. The previous finite spectral census was a separate route and is not needed for this dimension-free conclusion. [Razborov's survey and partial results](https://arxiv.org/abs/2104.09406) list girth, independence, and strongly regular cases in the general problem. Searches for this exact binary Cayley statement found no matching published proof; this is not a priority assertion.
