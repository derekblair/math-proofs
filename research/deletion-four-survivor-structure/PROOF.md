# Four-survivor row hull: sharp alternating support and exact linear oracle

The auxiliary finite channel chooses a uniform set of four distinct positions from a binary word and reports their bits in chronological order. This note proves sharp support in one notable direction and a polynomial-time exact support oracle for every linear direction. It does not determine the ordinary four-output information capacity or the iid deletion-channel capacity. The mathematical proof is written, with exact Python integer controls, not Lean.

Related primary work: [Kenyon, Patterns in sequences, arXiv:2601.04078](https://arxiv.org/html/2601.04078v1) §3 gives algebraic relations among fourth-order binary subword counts; Theorem 4.2 optimizes the **single** continuum pattern 1010, with global value 3/(4e²), not the simultaneous complement-invariant sum treated here. [arXiv:2607.02578](https://arxiv.org/html/2607.02578v1) Theorem 1.8 derives run-dependent bounds for an individual pattern. This initial comparison does not establish priority.

## 1. Exact answer for alternating outcomes

Fix j ones and l zeros, and assume both positive (otherwise the alternating count is zero). For i=1,…,j let z_i count zeros preceding the i-th one. For two chosen ones at i<k, set d=z_k−z_i. The count of possible alternating outputs is z_i d for 0101 and d(l−z_k) for 1010. Thus the total is
```
M4 = Σ_{i<k} (z_k−z_i)(l−z_k+z_i)
   = l Σ_i (2i−j−1)z_i − j Σ_i(z_i−mean(z))²
   = l²(j²−1)/12 − j Σ_i (u_i−mean(u))²,
u_i = z_i−(l/j)i.
```
The first equality is literal counting; the last is square completion using the centered coordinates (l/j)(i−(j+1)/2) and the sum of squares of consecutive integers.

Let g=gcd(j,l), q=j/g. The residues of u_i modulo 1 are the q equally spaced points modulo 1 each repeated g times. For any real center µ, take their nearest representatives in the half-open interval [µ−1/2,µ+1/2), including a consistent choice at a tie. The representatives are still equally spaced, with variance (q²−1)/(12q²). Replacing each original integer lift by its nearest representative cannot raise the sum of squared distances to µ; centering the new representatives at their own mean can only lower it further. Taking µ=mean(u) proves the universal lower variance bound. It is attained by the feasible nondecreasing integer choice z_i=floor(li/j), for which the residuals are evenly spaced in a period-one interval. Consequently
```
max_fixed_duty M4 = (j²l²−j²−l²+g²)/12.
```
No rounding of real calculations is used. At equality the nearest-lift argument even shows the residues must occupy one evenly spaced block: if the center's interval endpoint is a residue, then any consistent nearest block has mean µ±1/(2q) and the squared distance to µ is strictly above the minimum. Otherwise nearest lifts are unique, and equal variance forces exactly those lifts.

For global maximization at fixed n, write p=jl and d=|l−j|. When d>0, g≤d and the numerator is at most p²−2p. This bound is nondecreasing for integer p≥1. If n is odd the balanced counts have d=g=1, equality in that upper estimate, and largest p. If n is even, balanced j=l=m has numerator m⁴−m², greater than m⁴−2m² bounding all unbalanced possibilities. Thus the global maximum over all binary words of length n is
```
n²(n²−4)/192                 (even n),
(n²−1)(n²−9)/192             (odd n).
```
These formulas apply in the channel range n≥4. Literal alternating input attains them: if n even choose j=l and z_i=i; if n odd choose l=j+1 and z_i=i, giving residuals −i/j, evenly spaced. Complementation covers the other initial bit.

If the word has at most three switches, every alternating length-four sample in it must use all four distinct runs, else it includes an adjacent same-valued pair. Its count is at most the product of the four run lengths, hence ≤n⁴/256 (and zero if fewer than four runs). The global alternating maximum above strictly exceeds n⁴/256 for every n≥6: for even n, 1−4/n²>3/4; for odd n≥7, (1−1/n²)(1−9/n²)>3/4 by checking n=7 and monotonicity. Therefore no convex mixture of these short-run rows can generate the entire finite fourth-survivor row hull for n≥6. This does not exclude a short-run capacity optimizer.

## 2. Sharp continuum stability and a feature-channel corollary

In the continuum model sample four iid uniform times, sort them, and report the bits. For duty p∈(0,1) and one-time quantile u∈[0,1], let x(u) denote the fraction of zeros before the selected one. Given two chosen one-times at ordered quantiles u<v, the two zero samples alternate exactly if one lies between the ones and the other lies outside; their conditional probability is 2Δ(1−Δ), Δ=x(v)−x(u). The two ordered one quantiles have joint density 2 on u<v. Including the chance 6p²(1−p)² of exactly two of each color, this proves
```
P(0101 or 1010)
 = 24 p²(1−p)² ∫_{u<v} [Δ−Δ²] du dv
 = 24 p²(1−p)² [1/12 − Var(x(U)−U)],  U uniform [0,1].
```
The last identity uses ∫Δ=∫(2u−1)x(u)du=2Cov(x(U),U) and ∫Δ²=Var(x(U)). The exact supremum for fixed p is 2p²(1−p)², and globally 1/8. Equality of the relaxed row is possible only at x(u)=u: variance zero means x(u)−u is constant, and the range [0,1] forces that constant zero. In original physical time t=(1−p)x(u)+pu, this makes the one-location quantile uniform, so its relaxed density must be constant p. For pure binary signals with 0<p<1 the fixed-duty value is a supremum: repeating fine intervals each filled with one on a p fraction and zero elsewhere approaches the row, since collisions of sampled cell indices vanish and bits in distinct cells are independent with that duty. In particular an individual orientation can be maximized by a different nonconstant density, as in Kenyon's theorem; the simultaneous symmetric objective matters here.

If the receiver sees only the single bit “the four outputs alternate”, then this genuinely coarser channel has exact capacity given by the familiar binary Z-channel calculation. Let s be the sharp alternating probability from Section 1 divided by choose(n,4), or s=1/8 in the continuum supremum. A row of this post-processed channel is Bernoulli(r) for r∈[0,s]; the endpoints are a constant input and an alternating maximizer (or continuum approximants). All intermediate Bernoulli rows are convex mixtures of the endpoints, so the maximum information is log₂(1+2^(−h₂(s)/s)), with the s=1 endpoint interpreted continuously. Indeed, if the maximum row is used with probability w it gives h₂(ws)−w h₂(s); its critical output probability is 1/(1+2^(h₂(s)/s))≤s, and substitution yields the formula. This is not the capacity of the full sixteen-outcome channel.

## 3. Exact finite linear-support oracle

Let w_p be arbitrary rational weights on length-four outputs. Positive common denominator clearing reduces to integer weights; no nonnegative-weight assumption is required. At fixed j,l, linear objective on the unnormalized output counts can be written
```
constant + κ A² + Σ_{i=1}^j f_i(z_i),   A=Σ_i z_i,
```
where each f_i is cubic in z_i. This provides exact support even when the objective is not the alternating projection. To derive it:

- The count for singleton one after r zeros is Σ_i choose(z_i,r) choose(l−z_i,3−r). It is already a sum of cubic terms.
- Put z_0=0,z_{j+1}=l. For a single zero with r preceding sampled ones, the count is Σ_{t=0}^j (z_{t+1}−z_t) choose(t,r)choose(j−t,3−r), since any zero in gap t lies between t preceding ones and j−t following ones. Therefore its weighted contribution is G_j l+Σ_i(G_{i−1}−G_i)z_i, where G_t sums the weighted binomial product over r.
- For two ones at i<k and z_i=x,z_k=y, the six two/two outcomes in lexicographic order 0011,0101,0110,1001,1010,1100 have counts choose(x,2),x(y−x),x(l−y),choose(y−x,2),(y−x)(l−y),choose(l−y,2). The only mixed quadratic term is xy with coefficient w_0101−w_0110−w_1001+w_1010; summing xy over i<k gives (A²−Σ z_i²)/2. The x and y terms sum over i with multiplicities j−i and i−1.
- Constants are choose(l,4) and choose(j,4).

In particular the full row depends on the six moments Σz, Σz², Σiz, Σi²z, Σiz², Σz³, affine in these except possibly A². The DP computes
```
D_i(a,z) = max{ Σ_{s≤i} f_s(z_s) : Σ_{s≤i} z_s=a, z_i=z, 0≤z_1≤…≤z_i≤l },
D_i(a,z) = f_i(z)+max_{z'≤z}D_{i−1}(a−z,z').
```
For each previous total a−z compute running prefix maxima in z, leaving O(l) work per total and per level. Totals range 0…jl, so O(j²l²) arithmetic and comparisons for fixed duty, and summing all duties O(n⁵). Rolling memory O(jl²) is sufficient for scores; if desired retain predecessors for an attaining word with O(j²l²) memory. At the final level maximize D_j(A,z)+κA² over endpoints. For linear support of the actual probability rows divide by choose(n,4). Constant and empty-duty cases are direct. This oracle certifies any proposed outer linear inequality on the entire row hull and can construct support points. It does not by itself optimize convex KL over that hull and is not a proof of a four-survivor capacity formula.

## 4. Reproducible exact controls

Run `python3 check.py`. It computes all 4,080 literal words of lengths n=4…11, enumerating each four-position sample. Every alternating count is checked against the pair-sum identity; every duty maximum and floor-construction witness is checked exactly, and every global alternating optimum is checked. It separately compares the DP to the literal exhaustive optimum at every duty for 32 signed basis directions and 16 seeded signed contrasts (3,264 support checks). These finite tests independently exercise the formulas and signs and do not replace the all-n written proof.
