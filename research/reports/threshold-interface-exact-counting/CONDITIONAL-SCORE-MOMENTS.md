# Exact threshold tails via conditional score moments

This note gives a deterministic, instance-sensitive bit algorithm and two exact limits on support-based shortcuts. It does not claim an unrestricted threshold-circuit algorithm, lower bound, or first-discovery priority.

## Count only ambiguous coarse-score fibers

On a fixed a+b input split, let the integer top score be S=BQ+R, with B a positive integer and Q,R separate signed integer linear combinations of the same m bottom threshold outputs. This can be part of a supplied representation, or obtained by dividing the top weights by B with remainder. Include constants in the threshold or by a constant gate. Let [Rmin,Rmax] be any certified additive range for R, e.g. sums of its negative and positive weights. For cutoff T a coarse score q is ambiguous if Rmin < T−Bq ≤ Rmax. Fibers outside this interval are all accepted or all rejected, with no bound required on their numbers of distinct residual values.

For cap p on the number of Q values in a row and cap k on the number of R values in each ambiguous fiber, define F as the number of rows failing either cap. Recover each row's Q support A and masses by the univariate Hankel method using moments up to 2p; send above-cap rows to a direct fallback. This step can be skipped if a certified support list is supplied per row, and a supplied superset of size p also suffices. In an ambiguous fiber q, take the selector L_q(X)=∏_{t∈A,t≠q}(X−t), and put D_q=L_q(q) ≠ 0. Then
```
  sum_{y:Q(x,y)=q} R(x,y)^j
    = sum_y L_q(Q(x,y)) R(x,y)^j / D_q .
```
All divisions are exact. The numerator is a linear combination of mixed moments of total degree at most |A|−1+j. Recover small R support and masses from the conditional moments through order 2k as before. Each required fiber mass can also be computed with j=0. If an ambiguous fiber exceeds the cap, count the whole row directly once. For empty fibers from a supplied coarse support superset the zero mass already certifies no contribution.

Batch all row moments to total degree D=max(2p,p−1+2k). Expand powers of Q and R over the bottom outputs, quotient by g_i²=g_i, group by support and reuse the exact orthant counts. There are O(D²) mixed moments and at most (m+1)^D gate supports. The dual-table closed dominance primitive therefore gives total time
```
 (2^a+2^b) ((m+1)(n+1))^O(D) poly(n,m,L,p,k)
 + F 2^b poly(n,m,L)
```
for input coefficient bit length L, with logarithmic growth in B included in L. The Hankel solves and root bisection remain polynomial in the input and moment bit sizes. The balanced case gives 2^(n/2+o(n)) for p+k=o(n/log n), F=2^o(n), and m,L polynomial. This does not assume small total joint support. For a simple separation, let Q=z, R=z y_0 + Σ_{i=1}^b 2^i y_i(1−z), B=2^(b+2), and T=B+1, with z and the y on the right. Each row has exponentially many S values, but only Q=1 is ambiguous and has two residual scores; the products are each single bottom threshold gates. This example is also easily countable by other means.

## Mixed moment degree is sharp with known coarse support

For d,e≥1, use w equal to the Hamming weight of d−1 bits, u the Hamming weight of e−1 other bits, and one shared Boolean bit z. Set Q=w+((w+z) mod 2). In the first circuit take R_+=u+((u+z) mod 2); in the second take R_−=u+1−((u+z) mod 2). All these score coordinates are linear combinations of threshold indicators: w and u are sums of their prefix thresholds, and the parity of a nonnegative integer t is Σ_{j=1}^t (−1)^(j+1), i.e. the corresponding alternating sum of prefix indicators. Include the constant in R_− with a constant threshold gate when interpreting scores.

For fixed z the histogram of Q is the parity-z binomial slice in d bits, via Pascal's recurrence; the same holds for R_+ on e bits and for parity 1−z in R_−. Subtracting their joint histograms gives the tensor product Δ_d⊗Δ_e, where Δ_h(t)=(−1)^t C(h,t). Every mixed moment of total degree less than d+e vanishes on the difference by the finite-difference identity in one coordinate. Yet for B=e+1 and cutoff Bq+τ with 0≤q≤d and 1≤τ≤e, the difference in exact tail counts is (−1)^(q+τ) C(d,q) C(e−1,τ−1), which never vanishes. Coarse levels above q contribute zero to the difference; levels below q reject.

The coarse support is the same known interval 0,…,d in both representations. Let d=p−1. For e=2k−1 each ambiguous residual fiber has support k and the sharp required total degree is p+2k−2 (the univariate promised method needs order 2k−1). With e=2k an ambiguous fiber can have k versus k+1, so total degree p+2k−1 is necessary to certify the cap from mixed moments alone. These are data-identifiability statements with supplied coarse support, not unconditional time lower bounds or sharp coarse-support discovery guarantees.

## Every function has a score representation that defeats low-rank recentering

Given any integer-score representation [S≥θ] on n≥2 input bits, put H=n! n^(2n), t=H+2, 
E(z)=Σ_{i<j} t^(ij) z_i z_j and M=1+n!(n²t^(n²))^n. Use [S'≥Mθ] with S'=MS+E. The rewrite adds n(n−1)/2 bottom AND gates and O(n⁴ log n) bits to the maximum coefficient length. As 0≤E<M, the output is unchanged, including signed scores and ties.

For every split into a and b variables and every affine-independent ordered tuple x_0,…,x_s and y_0,…,y_s, the s-square mixed difference matrix with entries
```
S'(x_i,y_j)-S'(x_i,y_0)-S'(x_0,y_j)+S'(x_0,y_0)
```
has nonzero determinant. For E this matrix factors as D_X W D_Y where coordinate differences in D_X and D_Y have entries in {−1,0,1}, and W_{ij}=t^(ij) by original variable indices. Expand the determinant twice by Cauchy–Binet. For each contributing pair of coordinate bases, the uniquely greatest exponent of the W minor matches increasing indices to increasing indices, by strict rearrangement. The descending greedy basis of D_X dominates the ordered indices of every other basis coordinatewise, because it attains the maximum rank on every suffix. Likewise for D_Y. With all indices positive, only the two greedy bases reach the greatest exponent. Its coefficient is nonzero. The polynomial coefficient 1-norm is bounded by s!(n²)^s≤H by direct determinant expansion. Hence at t=H+2 the leading term dominates, and this determinant has 0<|det|<M by the entry bound n²t^(n²). The determinant for S' is congruent to it modulo M, so is also nonzero.

On a rectangle X×Y subtract arbitrary row and column offsets plus a real rank-r term, 0≤r<min(a,b). Suppose the residual has at most k distinct values in each row. If X has r+2 affine-independent points, take a nonzero coefficient vector on those rows annihilating the constant vector and the r left factors of the correction. There are r+1 homogeneous equations. This combination of original rows has at most k^(r+2) distinct values, since it differs from the same combination of residuals by a constant. If one value fiber contains r+2 affine-independent right points, their mixed difference matrix has a nonzero left kernel vector, impossible. Each such fiber therefore lies in affine dimension at most r, containing at most 2^r Boolean points by an injective coordinate projection. So either |X|≤2^r or |Y|≤2^r k^(r+2). On any rectangle cover of the entire assignment grid using separate such corrections, sum of axis lengths is at least 2^(n−r)/k^(r+2): every rectangle has area at most 2^r k^(r+2) times its own axis-length sum. This is near-exhaustive axis cost for polynomial k and r=o(n/log n), not a lower bound for algorithms that reuse axes differently.

The obstruction is to a raw-score representation. This particular perturbation is stripped exactly by floor(S'/M)=S. The first algorithm can use this known decomposition with Q=S, R=E: at threshold Mθ the value of Q already determines acceptance, so no fine fiber is ambiguous. The unrestricted task still needs to find useful, certified coarse descriptions or directly count the threshold tail for arbitrary input circuits.

## Independent checks and references

* `node conditional-score-moments-replay.js` checks 2,558 literal rows, 62,168 mixed-moment computations, 1,290 relevant fibers, and 9,450 sharpness tail identities. These are bounded tests. `lean CoarseScoreMoments.lean` checks generic selector extraction and the tensor zero-moment transfer, not the whole algorithm.
* `node raw-score-recentering-replay.js` checks 250,046 mixed minors, 114 splits, 744 signed/tied circuit decisions and 89,580 fiber tests. `lean ScoreRewrite.lean` checks the integer cut and nonzero-residue lemmas, not Cauchy–Binet or the full rewrite theorem. All audited Lean 4.34.1 declarations use only propext and Quot.sound (or a subset).
* Setup and exact orthant/count recovery references are in [the scalar-moment note](ROW-SCORE-MOMENTS.md). For basis ordering see [Vince, The Greedy Algorithm and Coxeter Matroids](https://people.clas.ufl.edu/avince/files/Greedy.pdf). These comparisons do not establish priority.
