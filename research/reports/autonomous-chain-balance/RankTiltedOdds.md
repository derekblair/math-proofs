# Rank-tilted, sharp dimension-free odds for arbitrary marked blocks

This gives a universal quantitative refinement of the Fishburn–Shepp odds inequality, not the full 1/3–2/3 conjecture. It removes the independence restriction from the earlier minimal-pivot block result and extends to several arbitrary groups and general low-predecessor pivots.

Let P be a finite poset of order n, a a distinguished point, and N=n−1. Let B₁,...,B_r (r≥2) be pairwise disjoint nonempty sets outside a, with sizes u_i and U=Σu_i. For S⊆[r], let C_S count extensions in which every element of each B_i with i∈S is before a and every element of each other B_i is after a. Extensions splitting a group belong to none of those cells. Write C₀=C_∅ and C_i=C_{ {i} }. No independence, separation, antichain, or internal-order assumption is made about the groups.

Let d=|{x:x<a}|. Then

$$
C_{[r]} C_0^{r-1}
\ \ge\
\frac{\prod_i(d+u_i+1)}{(d+1)^{r-1}(d+U+1)}
\prod_i C_i . \tag{1}
$$

For r=2 this is the strong odds bound

$$
\frac{C_{11}C_{00}}{C_{10}C_{01}}
\ \ge\
1+\frac{u_1u_2}{(d+1)(d+u_1+u_2+1)}.
$$

When the denominator is zero use the cross-multiplied inequality. By poset duality the two-group factor also holds with d equal to the number of strict successors, hence with the smaller of these two counts. For more than two groups duality gives the analogous star inequality around the all-before cell, rather than the same left and right cells. In particular **every minimal pivot with arbitrary mutually incomparable singleton probes has odds at least 4/3**, uniformly in ambient size. The factor in (1) is asymptotically sharp for each fixed d and size vector.

There is a stronger, exact rank-distribution factor. In a uniformly random linear extension conditioned on all groups after a, let K be the number of points before a. Define

$$
M_s=\mathbb E\left[\frac{(K+1)^{\overline s}}{(N-K)_{\underline s}}\right],
\qquad 0\le s\le U .
$$

The rising and falling factorials each equal one at s=0; these moments are finite since N−K≥U in this conditional extension. Then (1) holds with factor **M_U/∏M_{u_i}**, which in particular is at least its constant in (1). For an anchor forced to be first in the all-after cell and two singleton probes, the sharper factor is 2(n−1)/(n−2), instead of 4/3.

## Proof

### 1. Fix the continuous label of a; tilt the predecessor-ideal lattice

Use the uniform order-polytope model, with one continuous label in [0,1] for each point. The induced linear extension is uniform, since each valid permutation simplex has volume 1/n!. Fix the label t of a, let z=t/(1−t), and write Q=P−a. The points preceding a form a lower ideal I of Q containing all strict predecessors of a and no strict successors. The normalized slice volume for this fiber is

$$
t^{|I|}(1-t)^{N-|I|}
v(I),\qquad
v(I)=\frac{e(Q[I])}{|I|!}\frac{e(Q[Q\setminus I])}{(N-|I|)!} .
$$

On feasible ideals, v is log-supermodular: apply the normalized ideal inequality of Fishburn once to the ideals and once to their complementary upper ideals in the dual. The feasible ideals form an interval sublattice; extend v by zero outside it. Multiplication by z^{|I|} preserves log-supermodularity, since cardinality is modular.

Let A_S(t) be the slice volume summed over its marked group cell. The Ahlswede–Daykin four-functions theorem, applied to the ideal lattice with these group cells, implies the log-supermodularity of the table A_S(t): when taking meet and join, whole-block side conditions are preserved exactly at intersection and union. Iterating the inequality for disjoint index subsets gives

$$
A_{[r]}(t)A_0(t)^{r-1}\ge\prod_i A_i(t).
$$

It remains to exploit how the odds themselves change with t, rather than just integrating this inequality.

### 2. Each tilted group odds grows at least as its cardinality power

Put r_i(t)=A_i(t)/A_0(t), assuming the nontrivial case C₀>0 and all C_i>0. Each slice ratio is positive for 0<t<1, since it is a ratio of polynomials with nonnegative coefficients in z. In the tilted ideal measure conditioned on **all other marked groups being absent**, consider the event E_in that B_i is all included, and E_out that it is all absent. Do not exclude the partial B_i states in this intermediate measure. Its weight is log-supermodular on a sublattice. E_in is increasing and E_out decreasing. For every point w outside B_i, FKG gives

$$
\mathbb E[1_{w\in I}\mid E_{\rm in}]
\ \ge\
\mathbb E[1_{w\in I}]
\ \ge\
\mathbb E[1_{w\in I}\mid E_{\rm out}] .
$$

On B_i the rank difference is exactly u_i. Differentiating the finite positive generating polynomials therefore shows

$$
\frac{d}{d\log z}\log r_i
= \mathbb E[|I|\mid E_{\rm in}]-\mathbb E[|I|\mid E_{\rm out}]
\ge u_i.
$$

Consequently f_i(t)=r_i(t)/z^{u_i} is nondecreasing. So is r_i(t)/t^{u_i}, since z/t=1/(1−t) increases. This step is valid even when there are arbitrary relations between the groups or with their exterior.

### 3. Integrate through a common size-biased clock

Let μ be the probability density proportional to A₀(t), i.e. the label law of a in the all-after augmented poset. By Fubini, C_S/n! is the integral of A_S(t). The pointwise inequality gives

$$
\frac{C_{[r]}}{C_0}\ge\mathbb E_\mu \prod_i r_i,\qquad
\frac{C_i}{C_0}=\mathbb E_\mu r_i.
$$

Here is the elementary common-clock lemma. For a nonnegative increasing clock Z=z(t) (or Z=t), with r_i=Z^{u_i}f_i and all f_i nonnegative nondecreasing, let μ_s denote the measure tilted by Z^s. Higher powers stochastically increase the law: Chebyshev's covariance inequality applied under μ_s to an increasing function and Z^{s'-s} proves this for s'≥s. Repeatedly using that same one-variable covariance inequality on products of increasing nonnegative functions gives

$$
\mathbb E_{\mu_U}\prod_i f_i
\ge\prod_i\mathbb E_{\mu_U} f_i
\ge\prod_i\mathbb E_{\mu_{u_i}} f_i.
$$

Thus

$$
\frac{\mathbb E_\mu\prod_i r_i}{\prod_i\mathbb E_\mu r_i}
\ge \frac{\mathbb E_\mu Z^U}{\prod_i\mathbb E_\mu Z^{u_i}} .
$$

These observations can be applied first to bounded truncations; monotone convergence handles any unbounded functions. All needed clock moments are finite here. For Z=z, conditional on extension rank K+1 the label t is the Beta(K+1,N−K+1) order statistic. The beta-prime moment formula gives exactly M_s above. This proves the rank-dependent version.

### 4. Bound the clock using only the predecessor count

For Z=t, consider the all-after augmented poset, whose strict predecessor set D of a is unchanged. There can be no comparison from an outsider to a point of D, since that would make the outsider a predecessor of a. Scale the labels of D down from [0,t] to [0,1]. This gives a factor t^d. For fixed normalized predecessor coordinates and fixed exterior coordinates, increasing t only tightens comparisons from D to the exterior and from a to its successors, including the marked groups now required after a. No other new comparisons are produced by this scaling. Thus the density is t^d h(t) up to normalization, with h nonnegative and nonincreasing.

By a layer-cake representation of h, this law is a mixture of densities proportional to t^d on intervals [0,M]. Equivalently T=M V, with V independent of M, having density (d+1)v^d on [0,1]. In particular

$$
\frac{\mathbb E T^U}{\prod_i\mathbb E T^{u_i}}
=
\frac{\prod_i(d+u_i+1)}{(d+1)^{r-1}(d+U+1)}
\frac{\mathbb E M^U}{\prod_i\mathbb E M^{u_i}}
\ge
\frac{\prod_i(d+u_i+1)}{(d+1)^{r-1}(d+U+1)}.
$$

The last inequality is the elementary positive association of powers of a single nonnegative variable. This proves (1). Moreover z=t/(1−t) has the form t times an increasing factor, so the same common-clock lemma shows the rank-dependent moment ratio is at least the t-moment ratio. If any C_i is zero, the cross-multiplied statement is trivial. If all C_i are positive, choose feasible ideals from two different singleton cells: their meet belongs to the all-after cell, so C₀ is positive as required. The rank-moment expression is stated only when C₀>0.

## Sharpness and relationship to the known finite-size bound

Take d predecessors in a chain below a, and a below the k-th node of a separate m-chain (otherwise incomparable to the earlier chain nodes). Add the marked groups as separate chains having no relations to the anchor component or one another. The number of predecessors of a is exactly d. For a cell with s marked points before a, its count is the sum over j=0,...,k−1 of

$$
\frac{(j+1)^{\overline{d+s}}\,(m-j+1)^{\overline{U-s}}}{d!\prod_i u_i!}.
$$

This is just an independent interleaving count on each side, with j long-chain points before a. For fixed d and sizes as k→∞, k/m→0, this is asymptotic to

$$
\frac{k^{d+s+1}m^{U-s}}{(d+s+1)d!\prod_i u_i!}.
$$

Substitution in the star odds ratio gives exactly the advertised factor (1) in the limit. The groups are allowed to be independent in this witness; they were not assumed independent in the theorem.

The rank-dependent theorem is equality for independent marked groups with any exterior anchor component, because r_i(t)=z^{u_i} and the pointwise table factors. If K is fixed at k in the base cell, its moment factor is

$$
\frac{(k+1)^{\overline U}}{(N-k)_{\underline U}}
\prod_i\frac{(N-k)_{\underline{u_i}}}{(k+1)^{\overline{u_i}}}.
$$

For two groups this reproduces the finite-size factorial factor of SharpBlockOdds.md at the corresponding common and exterior sizes. The known sharp singleton size-bound follows by minimizing the two-group factor over k: each beta-prime moment increases with k, so mixing over K cannot lower the moment ratio below its least fixed-k value (apply positive association of the moment functions of K). The known singleton theorem is credited, not claimed as a new discovery.

One can also condition some marked groups to specified sides by adding comparisons. Applying the theorem to that augmented poset handles any two opposite cells of a rank rectangle, with the actual strict predecessor count after conditioning (or its dual successor count). This strengthens the conditional determinant approach when that count is small, without requiring a fixed ambient size.

## Application to two minima with completely arbitrary tails

Let a,b be the only two minima of P. Put S={z:b≤z, a≰z}, an ideal with no exterior predecessors. Suppose S\{b} has precisely two minimal elements x,y. Equivalently these are b's exclusive heads; b may have other covers already above a. There is no bound on tail lengths, width, or cross relations. Suppose the comparison probabilities Pr(a<x), Pr(a<y) are both strictly greater than 2/3.

Write p=Pr(a<b)=Pr(a first), q=Pr(b first, a second), and B,C,D for the three other (unconditional mass) cells in the b-first branch, with B,C its two opposite cells and D both heads before a. In P−b the only minima are a,x,y. There, "a before both heads" means a is first. Hence its all-after base rank is exactly one. Put m=n−1. The sharp fixed-rank bound just proved gives

$$
(m-2)qD\ge 2(m-1)BC,\quad\text{in particular }qD\ge2BC.
$$

Swapping the first two minima gives q≤p. The total a-before-both mass is J=p+q. We have B,C>2/3−J and D<J−1/3, since the two individual success probabilities exceed 2/3. If J≥2/3 then p≥1/3 immediately. Otherwise the displayed inequality and q≤p (also q≤J/2) imply

$$
\tfrac12 J(J-\tfrac13)>2(\tfrac23-J)^2.
$$

Solving yields

$$
p>\frac{15-\sqrt{33}}{36}=0.25709548\ldots ,
$$

improving the previously recorded 2/9 threshold for the arbitrary exclusive-two-head case, and the prior 101/400 leading-order threshold even in its much narrower two-by-three tail shape. If S\{b} has just one minimal head and a beats it strictly, the same first-two swap argument gives p>1/3, since then the success probability is exactly J. When the majority order has a second, it necessarily beats all incomparable heads; this is the intended reduction. The previously checked finite 875 late-order Farkas rows rule out a later than second in the specific two-by-three roster, so combining those rows with this theorem raises that local full-roster threshold to 257/1000. No general elimination of late majority placements for arbitrary tails or resolution of width three is claimed.

Note that the constant 2(m−1)/(m−2) for exactly three minima in the conditional poset is sharp: take a chain headed by a plus two isolated minima x,y. Its all-after base puts a first and its two probe odds factor; equality follows. This does not establish sharpness of the lower bound on p in the two-minimum reduction.

## Independent checks and prior art

RankTiltedOddsArithmetic.lean: five general finite arithmetic theorems, including the ordered weighted-list Chebyshev inequality and an exact integer contradiction if p≤257/1000 under qD≥2BC and the two majority directions. All kernel checks use only propext/Quot.sound, with no sorry or native_decide. The continuous slice, external FKG and Fishburn results, and full poset proofs above are written mathematics, not end-to-end Lean.

rank-tilted-odds-replay.cjs checks 2,200 seeded posets with exact integer subset counts (n≤13, hence Number DP counts are exact integers, and all products use BigInt), 10,474 positive group tables including 2,526 triple and 1,367 four-group tables, 17,055 dimension-free inequalities incl. two-group duals, 78,624 derivative rank-difference checks at three rational fugacities, 31,422 fixed-slice inequalities, 10,474 full rank-mixture inequalities and 5,718 fixed-rank cases. It also checks 48 exact asymptotic-family counts up to m=1,000,000. two-head-odds-replay.cjs independently covers 7,500 two-minimum graphs with arbitrary generated tails, 216 minority/head-direction cases satisfying the prefix hypotheses, and 13 exact three-minimum sharp odds fixtures. A separate initial census (minimal-anchor-scan.cjs) checked 729,410 triples from 14,000 seeded posets, no 4/3 violation; that census is empirical, not the proof.

Primary background: [Fishburn 1984 via Chan–Pak survey theorem 7.4](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf), the [Shepp XYZ inequality](https://doi.org/10.1214/aop/1176993791), [Ahlswede–Daykin four functions](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/ahlswede_daykin.pdf), and [current Aires–Chan–Pak–Panova 2609.30888v2](https://arxiv.org/abs/2609.30888). Indexed searches checked the exact minimal-anchor/strong-odds wording on Dec. 5; actual Google results page was inaccessible. No absolute priority assertion, universal 1/3 bound, or full conjecture solution.
