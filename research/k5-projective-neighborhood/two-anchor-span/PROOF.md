# Two-profile row-span quotient for exact signed K5

Use five tagged roles, n input labels, m explicit pair entries (structural zero entries permitted), arbitrary pair and unary weights, and an ordered field with exact unit-cost arithmetic and order comparison. The algorithm recognizes the model below from the input. No decomposition, numerical-rank verifier, or fast matrix algorithm is supplied by the input. This is an arithmetic-operation bound, not a rational bit bound or a Lean result.

## Exact contraction-preserving rank compression

Fix a quotient role E, a free D, and two anchor roles A and B; C is the remaining role. Discard E rows having an all-zero anchor factor, all-zero D row, or zero E unary. Normalize each nonzero A and B row by its first nonzero entry. Group E labels by their pair of supported normalized profiles (equal sparse strings with labels and coefficients). Let α_e and β_e be their normalization factors and write λ_e = u_E(e)α_eβ_e.

For a group g, let X_g(e,c) and Y_g(e,d) be its original C and D rows, restricted to its active C and D columns. Choose independent **original** C rows B_g(j,c), j=1,...,r_g, and certify
$$
X_g(e,c)=\sum_j H_g(e,j)B_g(j,c).
$$
Then replace the group by r_g synthetic E labels (g,j). Give each the same two normalized anchor rows, C row B_g(j,·), unary 1, and D row
$$
Z_g(j,d)=\sum_{e\in g} \lambda_e H_g(e,j)Y_g(e,d).
$$
For each fixed external assignment (a,b,c,d) the E-sum for this group is unchanged by distributivity, including signs and exact cancellations. This does not require C rows to share support, be proportional, or be sparse linear combinations. A zero-rank group contributes nothing.

Charge the conservative quotient budget Q = Σ_g r_g D_g, where D_g is the number of distinct D columns with any nonzero Y_g entry. This counts all possible basis-index/D-label cells before numeric cancellation (even cells never touched by a nonzero basis coefficient). The algorithm can optionally use the actual union of touched cells without changing the algebra, but the theorem uses the more reproducible conservative Q. A/B total representative row mass cannot increase because r_g≤|g|. C row mass cannot increase since all basis rows are original. Six pair factors are unchanged, so quotient edge mass is at most m+Q. Build Z by scanning original Y entries and their ≤R basis coefficients in O(m(1+R) polylog(m+2)), for R=max_g r_g. Memory for each group may reuse recognition arrays, and the certified coefficient rows may be retained until Z has been built for that group.

## Sparse exact recognition

Token tries with ordered children classify the two anchor profiles in O(n+m log(m+2)) exact operations. For one group keep basis rows B as sparse dictionaries, pivot columns P, the inverse of the square restriction V=B[:,P], and Gram matrix G=BBᵀ. Given a sparse row x, the only possible representation is h=x[P]V⁻¹. Test
$$
||x-hB||^2=||x||^2 -2\sum_{c\in \operatorname{supp}x}x_c(hB)_c+hGh^T.
$$
The sum of squares vanishes iff componentwise residual is zero over an ordered field. This takes O(|supp(x)|r+r²) arithmetic plus sparse dictionary probes and does not scan all group columns on a dependent row. On a nonzero residual, if at the rank cap reject. Otherwise find its first nonzero active coordinate by scanning all N_g active C columns; this costs O(N_g(1+r)) and happens at most R times per group. The chosen new coordinate is not already in P, and its residual is the nonzero Schur complement of the bordered matrix. Update the inverse by the bordered inverse identity in O((r+1)²). Compute the new Gram row against old basis rows via x's support; the new diagonal is its squared norm. Retain old coefficients with implicit zero tails on newly selected basis rows; a new basis row receives its unit vector. The exact zero test, validity of the border, and prior coefficient certificates prove the returned basis representation. Use exact comparison/equality (no floating point). The sum of N_g over all groups is at most original C-row support mass, and total row count is O(m) after discarding incident-free E labels. Hence O(n+m(1+R)² polylog(m+2)) arithmetic/comparison operations, including rejected candidates. In particular rank caps work without any uncharged dense basis computation. Arbitrary finite/complex fields are not included by this proof: their nonzero vectors may be isotropic. Arbitrary rational input cannot be advertised with the same bit exponent, since inverses, Gram norms, and aggregated D rows can grow denominators.

Try at most 60 role choices (5 choices of E, 4 of D, and 3 choices of the unordered anchor pair). Under max rank R≤m^.38 and Q≤m^.7, recognition and construction cost O(n+m^1.76 polylog(m+2)). All power comparisons for these thresholds can use exact integer powers of counters. A failed rank cap or failed Q bound is a safe rejection, not an unsound acceptance.

## Why the exponent follows, and a wider threshold

Use C-only peel at quotient degree m^δ and count each pinned K4 by grouping its actual ED edges into an axis with A and B singleton axes. Keep every high C label for the core, which groups actual AB pairs, actual ED pairs and singleton C. For three groups all factors partition into internal products and the three cross products; two matrix factors and a dot with the third give the exact sum. The asymmetric exponent is [Amanov–van den Berg–Zuiddam, Theorem 1.2](https://arxiv.org/html/2610.30054v1), denoted W. With Q≤m^γ, m+Q=O(m); total C degree is O(m). The ED-edge lists in C pins have aggregate length at most
$$
T_{CDE}\le\sqrt{m_{CD}m_{CE}m_{ED}}=O(m^{1+\gamma/2})
$$
by the Frobenius triangle inequality for Boolean structure. Build low-pin ED lists by testing neighbor products at total cost O(m^{1+δ}) up to lookup factors. Within a dyadic bucket with maximum degree m^x and maximum local ED list m^y, cardinality is O(m^min(1−x,1+γ/2−y)), with y≤2x. The per-pin exponent is x·W(y/x,1,1), monotone and 1-Lipschitz as a function of y. Combined exponent is maximized at y=min(2x,x+γ/2). Maximizing over x≤δ, the resulting pin exponent is
$$
P(γ,δ)=
\begin{cases}
1+17δ/8,& δ\le γ/2;\\
1+γ/2+δ+δ^2/(4(δ+γ/2)),& δ>γ/2.
\end{cases}
$$
The core exponent is W(1,γ,1−δ), with the usual dimension-product cost included. For γ=.7 and δ=.3759 these exponents are 14721783/8296000 and 31010153409/17474800000, both <1.774565. Thus the exact recognized theorem is O(n+m^(1.774565+ε)). The same proof with γ=.997 and δ=.47 gives P=1599/800 and W=42247102681/21136400000, both <1.998785: even this weaker deterministic quotient compression is enough for strict subquadratic time (recognition remains below). At γ=1 this particular degree/core tradeoff cannot be strictly subquadratic: δ≥8/17 gives P≥2; for δ<8/17 the core third dimension exceeds 9/17>1/2, so W(1,1,1−δ)>2. This is a limitation of this bound, not a lower bound for K5 algorithms.

## Strictly extends the projective-three-profile sufficient condition

Whenever each fixed two-anchor group consists of a single normalized C profile, its local C rank is one. More generally, two-anchor groups may contain many different projective C classes without having low rank; the theorem does not guarantee acceptance on every former input simply by running this one dispatch. To accept the union of the previous family and this strictly new branch at the same exponent, run the former three-profile recognizer as a separate branch. The next complete-support family demonstrates strict enlargement.

Let L≥2. Roles A,B,C,E have L^25 vertices each; D has L^17. Every pair support is complete and weighted positively. Group E into L^17 equal blocks of size L^8. For each of the A and B anchor factors, use one distinct Vandermonde row per group, with first column 1. These factors have rank L^17. For E-to-C, give each group its own L exponent-profile rows v(g,j)=(b(g,j)^k)_k, using positive distinct integer bases b(g,j) across all groups and j=0,...,L−1. Their global union is independent by the first L^18 columns of a Vandermonde matrix. In group g, the row of e is Σ_j t_e^j v(g,j), for positive within-group distinct integers t_e. The L^8 rows have rank L in each group, with L^18 global rank. The normalized rows are all distinct: inside a group, comparing independent coefficients (first is 1) identifies t_e; different groups use disjoint sets in an independent basis. Choose E-to-D and all non-E factors to be rectangular, bidirectionally projectively distinct Vandermonde matrices (with distinct positive bases; powers beginning with 0). Both directions are distinct since the first two coordinates distinguish row ratios and column ratios, and all have full rectangular rank. Take E unary 1.

If E is the three-profile quotient role, any three other roles include at least C or D, whose projective rows distinguish all E labels. For any other quotient role, among the three profiles at least two go toward non-E roles, whose full-support Vandermonde factors distinguish all labels. Therefore all 20 choices of former triples yield only singleton groups; each untouched free pair already has at least L^42 cells, compared with m^.7=Θ(L^35). All ten original numerical ranks are ≥L^17=Θ(m^.34), above the previously used single-factor m^.3273 threshold; no claim about other weighted rectangle or numerical-rank methods. The two-anchor rank quotient succeeds, since Q=L^17·L·L^17=L^35≤m^.7 for the input m. This is a dense weighted rank stress family with m growing via all original pair lists, not padding by zero isolated vertices.

## Exact fixed-class representation barrier

For a fixed pair of anchor profiles, the entire remaining group contribution after stripping the anchors is the matrix M_g=X_gᵀ diag(λ)Y_g. Any replacement by k synthetic E labels that preserves the group contribution for every (c,d) has M_g as a sum of k outer products on C×D, so k≥rank(M_g). An ordinary rank factorization attains this minimum if no sparsity/input-cost constraint is imposed; the theorem's basis can overestimate rank(M_g) by refusing to assume cancellation across D. For instance X=Y=I and λ=1 force k equal to the original group size; the all-positive dense example X=Y=V with square nonsingular Vandermonde V also forces this since VᵀV is nonsingular over the rationals. This is only a barrier to reducing the number of rows in a per-group contribution-preserving scheme, not to other decompositions or global K5 algorithms.

The local checker uses exact rational inverses/Gram tests, independent Gaussian rank and literal original/quotient output comparisons, limited-rank refusals, exact envelope endpoint arithmetic, and a reduced-size explicit separation/barrier family. Timings do not benchmark fast MM, and no external priority is claimed.
