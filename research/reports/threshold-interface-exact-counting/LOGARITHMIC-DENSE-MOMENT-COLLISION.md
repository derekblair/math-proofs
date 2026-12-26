# Logarithmically many dense score moments can agree across a near-unit acceptance gap

2026-12-03. This replaces the √log log n moment budget in the earlier dense collision with **Θ(log n)** exact moments, for every fixed desired acceptance gap below one, while keeping a Θ(log n) Walsh gap and polynomial-size dense ±1 bottom gates. A separate parameter choice obtains a gap tending to one and Θ(log n/log log n) moments. Both resulting Boolean functions depend on every input coordinate. This refutes a score-summary strategy, not general CAPP or SAT.

For any fixed integer a≥8, choose a power of two L≥16a with L<32a. For every r≥1 we build two n-input circuits, n along an infinite family, with r=Θ(log n) for fixed a, satisfying the following. After fixing any b<d input variables, d=Θ(log n), for every integer j≤2r+2 the low-degree Walsh projections of their j-th **raw score powers** agree at every degree below d−b. Their acceptance probabilities differ by at least 1−4/a−q^{−(g−1)}, with q=2^k and g=2^{16k} introduced below. Setting a polynomial in r instead gives 1−o(1) gap and r=Θ(log n/log log n). There is no assertion about low-degree Fourier projections of the thresholded outputs.

## A constant-gap moment collision with small common denominator

Let X_j=L²j² for 1≤j≤r, let ℓ_j be the Lagrange basis on those nodes, and let
```
G(x)=∏_j (1−x/X_j),    g1=G(1),    ga=G(a²),
c_j = [ga·ℓ_j(1)−g1·ℓ_j(a²)]/(Lj).
```
Form the signed measure
```
σ = ga(δ_1−δ_{−1}) − (g1/a)(δ_a−δ_{−a})
    − Σ_j c_j(δ_{Lj}−δ_{−Lj}).
```
It is antisymmetric, hence all its even moments vanish. For the odd moment 2u+1 with u<r, Lagrange interpolation gives Σ c_j(Lj)^(2u+1)=ga−g1 a^(2u), exactly the two main atoms' contribution. Consequently all moments through 2r vanish. No atom is zero.

For the accepted positive half-line, normalization of the Jordan positive and negative parts of σ gives a probability gap at least (ga−B)/(ga+B), where B=g1/a+Σ|c_j|. The key cancellation is
```
ℓ_j(x)=ℓ_j(0) G(x)/(1−x/X_j),
c_j = ℓ_j(0) ga g1/(Lj) · [1/(1−1/X_j)−1/(1−a²/X_j)].
```
Since |ℓ_j(0)|=2(r!)²/((r−j)!(r+j)!)≤2 and 0<g1,ga≤1, we have |c_j|≤8 a²/(L³j³). Thus B≤1/a+16a²/L³≤(1+1/256)/a and ga≥1−2a²/L²≥127/128. This proves gap at least 1−3/a. Without cancellation in the brackets, the elementary estimate would lose a harmonic factor.

**Common denominator bound.** For any integer s, the odd part of the denominator of G(s²) cancels completely: write its numerator as ∏_{j=1}^r(Lj−s)(Lj+s) and denominator as L^{2r}(r!)². For each odd prime p and each p^e, each linear factor progression contributes at least floor(r/p^e), since L is invertible modulo p^e. Its dyadic denominator has O(r log(2L)) bits.

For ℓ_j(s²) the same numerator omits one index, so contributes at least 2 floor(r/p^e)−2. The absolute node-difference denominator is
```
L^{2r−2}(r−j)!(r+j)!/(2j²),
```
which divides L^{2r−2}(2r)!. For odd p, at each e≤log_p(2r) the deficit relative to floor(2r/p^e) is at most three; for e beyond this the denominator has no contribution. The combined odd denominator for all j is therefore at most lcm(1,…,2r)^3 in the divisibility sense. The dyadic part costs O(r log(2L)) bits. Finally 1/(Lj) costs one more lcm and log L, and the main atom factor a costs log a. The standard elementary bound log lcm(1,…,N)=O(N) follows by halving: prime powers in (floor(N/2),N] contribute divisors to the central binomial coefficient up to its at most one exceptional boundary power; that factor is at most N. Thus the full signed histogram has a common positive denominator D with log D=O(r log(2L)+log a). The argument includes integer s that are nodes, since any zero interpolation values already have denominator one.

## Exact first distinguishing moment

The same cancellation gives two additional matched degrees. Set P(x)=∏_j(x−X_j)=(-1)^r(∏_j X_j)G(x). The interpolation residual of the monomial x^r is P(x), so at odd degree 2r+1 the signed moment is 2[ga P(1)−g1 P(a²)]=0. Degree 2r+2 is even. At x^(r+1) the interpolation residual is (x+Σ_j X_j)P(x), by polynomial division. Hence the first nonzero signed moment, at 2r+3, is

```
2 (−1)^r (∏_j X_j) ga g1 (1−a²).
```

This vanishing depth is optimal for the 2r+4 available signed support sites: the square Vandermonde on distinct sites implies any signed vector vanishing through degree 2r+3 must be zero. Shared padding introduces no new support sites in the first-group tables. After the common independent helper score is added, the first distinguishing moment is still exactly 2r+3 by the binomial expansion, since all lower terms cancel. Thus the result is not just an asymptotic bound but an exact boundary for these examples. Each replayed histogram checks the residual formula.

## Boolean realization with only O(k) syndrome coordinates

Multiply σ by D. Let M be the common integral mass of each Jordan part. For a power q=2^k≥4aM, replicate each integer histogram by the same even number t=2 floor((q−1)/(2M)), then pad both identically to q samples. The unfilled mass is in [1,2M]; put one common padded sample at +1 and the others at −1. Each distribution now has an **odd** number of positive entries and contains +1, and the acceptance gap is at least 1−4/a. Use them as tables A⁺ and A⁻ on F₂^k. Take k=Θ(r log(2L)+log a) with a sufficiently large constant so the bound on M is covered.

Use h=16k syndrome coordinates, not the q−1-coordinate simplex. Select h nonzero columns v_i in F₂^k so that every nonzero a' has at least h/4 columns with a'·v_i=1. For independently uniform nonzero columns the expected number of bad a' is less than (2^k−1)e^(−h/8)<1. One can explicitly choose the columns by conditional expectations: compute each binomial tail exactly, try all 2^k−1 possibilities at the next column, and choose a minimizer. This is polynomial in 2^k; all integer numerators have O(hk) bits. The code has full rank, every column is nonzero, and the syndrome Λ is uniform. The pullback of any table consists of Walsh characters supported on the corresponding codewords; all nonconstant supports have degree at least d=h/4.

Take g=2^h independent groups, n=gh; let W count the nonzero syndromes among groups 2 through g. Set both scores to g A^±(Λ₁)+W, with cutoff g+1. Any negative atom fails. Atom +1 passes precisely when W≥1, and all larger positive atoms pass. Hence the gap loses at most q^{−(g−1)}. With W≥1, acceptance in group 1 is the indicator of an odd-cardinality syndrome subset, which cannot be invariant under translation by any nonzero vector (translations pair up the points). Thus every group-1 input is essential. For each other group, set A^±=+1 and all other helper syndromes zero: flipping its chosen coordinate from syndrome zero makes the output accept. Both circuits have no inessential padding.

Since the two first-group tables match all moments to degree 2r+2, the total scores do too by independence of W and the binomial expansion. Every nonconstant Walsh term of any raw score-power difference is a nonzero character of the full direct-sum code; it has degree at least d. Fixing b<d coordinates can lower the degree of a character by at most b, so the exact projection agreement persists under arbitrary and even adaptively selected such restrictions.

To implement the scores with dense bottom halfspaces, use the [Walsh finite-difference compiler](DENSE-SCORE-FOURIER-MASK.md) separately on each group: for each nonzero Walsh subset S of size t, weight (Σ_{i in group} z_i x_i+Σ outside y_i)^t by the character χ_S(z) over all group sign assignments z. Its sum is 2^h t! χ_S(x). Telescope the integer powers on [−n,n] into dense ±1 thresholds. Share the same gate bank over all Walsh degrees and all terms in the group; use common integer multiplier q·2^h·h!, clearing 1/q table coefficients and all factorials, and scale the cutoff likewise. Total bottom gate count O(ng2^h) is polynomial in n, and the top weights have polynomial bit length. Since log n=Θ(k), the stated r,d scalings follow.

## Verification and limits

Run `node check-logarithmic-dense-moments.js`. Exact replay checks 31 histograms (up to r=64), 617 nontrivial integer moment identities, 648 denominator divisibilities, 151 greedy codeword distances across seven code builds, 12,288 dense power telescopes and 128 mixed-degree compiled scores, 160 pivotal-coordinate tests and 33 mixed-moment checks. These exercise the ingredients separately rather than materializing the very large asymptotic families. General proof is written, not Lean-verified. Related primary sources: [Sherstov on rational sign approximation](https://web.cs.ucla.edu/~sherstov/pdf/hshs.pdf) and [Chen–Tal–Wang on threshold-circuit CAPP](https://eccc.weizmann.ac.il/report/2026/039/). Neither a global CAPP lower bound nor independent priority is claimed.

## Affine conditioning and concrete Lean witnesses

The argument also gives a code-relative guarantee for arbitrary parity restrictions. Let K be the span of the linear forms defining a nonempty affine restriction, and C the direct-sum code of all groups. Write E_j=S_+^j−S_-^j, whose Walsh support lies in C−{0}. The restriction indicator has Fourier support in K. Therefore for a tested character χ_T, the normalized conditional expectation of E_jχ_T is zero whenever (T+K)∩(C−{0}) is empty. In particular, all tested characters of degree ≤u agree if every nonzero codeword has Hamming distance greater than u from K. If all restriction forms have supports in a union of at most b coordinates, this follows from b+u<d. An arbitrary high-weight parity can align with a codeword; no claim for all arbitrary codimension-b restrictions. The additional literal replay checks 7,192 orthogonal conditional projections and observes 174 differences in aligned cases of a small example.

[Lean 4.36.0 finite checks](LogMomentWitness.lean) establish ten equal moments, a distinct eleventh moment, and acceptance gap >3/5 for an explicit integer histogram pair, and length 64, nonzero columns and minimum distance at least 16 for a concrete syndrome template. All except the last are axiom-free; the distance check uses only propext. These are kernel `by decide` checks of separate ingredients, not an end-to-end formalization of the circuit family or its asymptotics.

## Matching the margin certificate's degree scale

The fraction near threshold can be negligible even in these examples. Represent the same top decision by the half-integer cutoff g+1/2, since the raw score is integer. Let D=g(Lr+2), a bound on the absolute centered score in either circuit. When W≥g/2, a positive first-group atom yields centered score at least g/2−1/2≥g/4; a negative first-group atom stays even farther below the cutoff. Thus the normalized margin is at least γ=1/(4(Lr+2)) except on W<g/2. That failure needs at least g/2 helper syndromes to be zero. A union bound gives Pr(W<g/2)≤2^(g−1) q^(−g/2). In particular the near-cut mass β from [the deterministic moment certificate](OPTIMAL-MOMENT-ACCEPTANCE.md) is negligible here, not close to one.

For fixed a and L, the two distributions remain indistinguishable by exact moments through 2r+2 despite a constant acceptance gap and margin scale γ=Θ(1/r). Thus the Θ(1/γ) degree scale is necessary in this moment-only context for fixed constant error, in the same sense that the preceding positive certificate guarantees O(1/γ) degree. This says nothing about methods that inspect the actual representation or use queries beyond score moments.

## Sharper denominator from independent Neon XHigh peer review

The completed public arithmetic peer check gave the stronger explicit common denominator
```
Q = (2L)^(2r−2) binom(2r,r)
```
for **all** evaluations ℓ_j(s²) with j in [1,r] and any integer s, uniformly in s. The following is the independently verified argument; it tightens the finite constants, not the logarithmic exponent in this report.

Write numerator as ∏_{x∈I_j}(s+Lx) and denominator as L^(2r−2)∏_{x∈I_j}(j−x), where I=[−r,r]∩ℤ and I_j=I−{0,j,−j}. For odd prime power z, write F(c) for the multiplicity of residue c in I and R(c) for its multiplicity among the three removed points. Numerator and denominator factor counts at this level are F(u)−R(u) and F(j)−R(j), with u=−s/L mod z. The frequencies F differ by at most one, F(j)=F(−j), and F(0)≥F(j)−e where e=floor(2r/z)−2 floor(r/z)∈{0,1} (use F(0)=2 floor(r/z)+1 and F(j)≤floor(2r/z)+1).

* If z divides j, R(j)=3, and the numerator has no deficit: either u=j as a residue or R(u)=0.
* Otherwise 0,j,−j are distinct residues. For u=±j the frequency is the same, for u=0 the deficit is at most e, and all other u gain one against the at-most-one full-interval deficit.

Summing e over the powers of each odd prime gives exactly its valuation in binom(2r,r). For prime 2, the earlier factorial denominator formula gives valuation at most 2(r−1)log₂(2L): v₂((r+j)!)+v₂((r−j)!)≤2r−1 and the factor 2j² lowers it by at least one. A zero numerator is trivial. Thus Q clears each denominator. Its size is at most (2L)^(2r−2)·2^(2r). The independent replay adds 6,240 exact denominator divisibility checks over multiple powers of two and squares both inside and far outside the node set.
