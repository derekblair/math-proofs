# Linear-fraction robustness with no loss in the seed sign-rank exponent

This strengthens the preceding all-balanced-split construction. In particular it is a nonuniform existence theorem for THR∘THR, not a new lower bound on unrestricted circuit evaluation time. Its standard fixed-split seed is Chattopadhyay–Mande (SIAM J. Comput. 2022, Theorem 5.1; https://ir.cwi.nl/pub/31975/31975.pdf).

**Theorem.** There is an absolute c>0 and a polynomial-size depth-two threshold family on n bits with the following properties:

1. After fixing any subset of at most c n bits to arbitrary values, *every* 1/3-balanced partition of the remaining bits has communication sign rank 2^{Ω(n^{1/4})}.
2. Its unrestricted exact model count is given by a polynomial-time integer formula.
3. The family is nonuniform; two probabilistic existence arguments supply hardwired coefficients and layouts. The proof does not give a deterministic polynomial-time construction of those choices.

The crucial improvement over deleting contaminated equality blocks is to allow a large reservoir of free pairs to cancel the contribution of already fixed pairs, while retaining dissociation on the selected free crossing coordinates.

## 1. A modular bank with both dissociation and robust coverage

Let w grow, M=2^w, and take m=17w indexed weights in Z/MZ: the w deterministic powers of two, followed by 16w independent uniformly random residues. For all sufficiently large w there is a choice having both properties:

(A) Every subset of at least 14w of the random indices has subset sums covering Z/MZ.

(B) No nonzero signed combination (coefficients in {-1,0,1}) supported on <=d=floor(w/1000) indices of the entire bank is zero modulo M.

Proof of (A): fix exactly r=14w random indices and a target b. For each nonempty subset I of the r indices, let X_I indicate sum=b. Each has expectation 1/M; any two distinct nonempty subset sums are independent uniform residues. Indeed if the two subsets are disjoint or neither contains the other, pick one index from each difference; for containment pick an intersection index and a difference index, and condition on all other weights. The two varying weights map to the two outputs by a matrix of determinant ±1, a bijection modulo M. Therefore the X_I are pairwise independent and their sum has variance at most its mean (2^r−1)/M. Chebyshev bounds the probability of zero hits by M/(2^r−1). Union bound over M targets and all binomial(16w,2w) choices of indices gives at most

    binomial(16w,2w) M²/(2^{14w}−1) <= 2^{9w} * 2^{2w−14w+1} = 2^{1−3w},

using binomial(n,k)≤(en/k)^k. Larger index sets contain one of size 14w.

Proof of (B): a nonzero signed combination involving only basis indices has absolute value <M and cannot vanish, by binary dominance. A combination involving at least one random index is uniform modulo M after conditioning on all the other weights, since a nonzero coefficient is ±1. The number of combinations of support at most d is ≤sum_{i=1}^d binomial(17w,i)2^i ≤2^{w/2} for all sufficiently large w (for example use (d+1)(34 e w/d)^d). Union bound gives failure probability at most 2^{-w/2}. The sum of the two failure bounds is <1. Both properties therefore hold simultaneously.

This uses independent random indexed weights including possible repeated residues in the sampling model, not a cryptographic assumption. The deterministic basis makes the unrestricted model count particularly simple.

## 2. A robust matching layout

Take even N, w=floor(N^{1/4}), m=17w, l=floor(N/(2m)). Use the complete-graph circle one-factorization of N data bits into N−1 perfect matchings. Randomly and independently permute each matching before grouping its first ml edges into l blocks of m pairs.

Fix a sufficiently tiny but absolute constant delta (e.g. 2^{-40}). A fixed-data set S with |S|≤delta N touches at most |S| pairs of any matching. Call a block contaminated if at least ceil(m/16) of its pairs touch S. For one block in a uniformly permuted matching,

    Pr[contaminated] <= binomial(m,ceil(m/16)) (2 delta)^{ceil(m/16)}
                      <= 2^m (2 delta)^{m/16}.

The probability any block of a matching is contaminated is at most p=l times this bound. For each fixed S, independence across the N−1 matching permutations implies probability that at least ceil(N/64) matchings are contaminated is at most 2^N p^{ceil(N/64)}. Union over all <=2^N fixed sets gives 2^{2N} p^{ceil(N/64)}<1 for large N, since m grows as N^{1/4} and the base exponential in m decays. Thus select a single layout where for *every* S of size at most delta N, fewer than N/64 matchings have any contaminated block. No randomness is needed at evaluation time.

As before use two matching-selector Hamming weight groups each of size h=floor(N/100), with residues modulo q=ceil(sqrt(N−1)), and use an independent local parity flag of h0=max(1,floor(m/100)) bits per block. Combined auxiliary count is <N/16 for sufficiently large N, and n=Θ(N). For any fixed subset of total size a≤c n, choose c small enough that a≤delta N, h−a>=q−1, and at most l/256 flags have all their bits fixed (since a/h0<=O(delta l)). Thus every matching remains selectable and all but a tiny fraction of flags remain adjustable.

For any 1/3-balanced partition of the remaining variables, let A,B be its unfixed data sets. Both have >=N/4 data vertices, using the actual auxiliary count <N/16 and a<=delta N. Across the one-factorization total unfixed crossing count >=N²/16, so >=N/16 matchings have at least N/32 such crossing pairs (as in the preceding report). At least one of those has no contaminated block. Its discarded trailing pairs are <m=o(N), so retained crossing count >=N/64. At least l/64 blocks have >=m/128 unfixed crossing pairs, by summing the contributions of the good and other blocks; at most l/256 flags are forced. Keep any k=Θ(w³) admissible blocks with k sufficiently small that this many good blocks exist and seed width t=ceil(k^{1/3}+log_2 k)≤d and <=m/128. For example choose admissible k on the scale (w/4000)^3 for large w.

## 3. Exact seed restriction despite fixed mismatches

Define each block test to be the modular equality of its paired differences

    sum_{p=1}^m a_p (x_{u_p}−x_{v_p}) = 0 mod M.

The whole function is the sign flag of the highest true block in the selected matching, or positive if none is true. Invalid selector codes are positive.

In each kept block retain t unfixed crossing pairs as the free seed variables. All already fixed pairs and partially fixed pairs can be completed or left fixed; if exactly one endpoint is fixed, set its partner equal. The resulting fixed contribution is a known residue D_0. Excluding all touched pairs, plus the retained t pairs, leaves at least 16w−m/16−d>14w random indices with wholly free endpoint pairs. Property (A) gives a subset of them with sum equal to −D_0 mod M. Assign their endpoint differences to 1 and all other remaining differences to 0. The resulting modular equality on the retained free pairs is precisely their equality, by property (B). Orient the pair endpoints by the partition; reversing an orientation only changes a sign in the dissociated sum and does not change the equality.

For each unkept block use the same reservoir argument, this time choosing constant residue 1 instead of 0, so the test is false. There is no conflict because the selected matching's blocks are vertex disjoint. Set the adjustable flags in increasing kept-block order to alternating signs via their parity bits, respecting any already fixed flags; all other flags are irrelevant. Fix all selector bits to the selected code and all unused data bits arbitrarily. The communication matrix under the original partial assignment contains an exact copy of E_{k,t} as a submatrix, with endpoints on opposite sides. The published OMB/equality seed lower bound 2^{Ω(k^{1/3})}=2^{Ω(N^{1/4})} proves the main assertion. This argument uses arbitrary fixed values, not merely random restrictions.

## 4. Exact threshold compiler; easy exact count

For a block let D be the integer sum of its weighted pair differences, |D|<mM. Its modular equality holds iff D=zM for some integer −m≤z≤m. For every concrete selector Hamming pair (s,t) giving a valid matching and every concrete local parity-control weight p, enumerate each z in that range; encode the conjunction as

    (D−zM) + K[(Z−p)+(h0+1)((S−s)+(h+1)(T−t))]=0,

where K=2mM+1 separates the signed low digit from the higher radices. Nested radix uniqueness is proved in AllSplitRank.lean. An exact equality is the difference of two ordinary integer threshold gates. Only one z and one concrete control tuple can match in a block; the top weighted decision-list sign is exactly as in the preceding report. Number of exact tests O(l·h0·h²·m)=O(N^{13/4}); bit lengths are polynomial, including top decision-list weights.

Despite the worst-case restriction rank bound, the exact model count has a closed form. For every valid matching, one endpoint from each of the w basis-weighted pairs constitutes a uniform binary number modulo M after fixing all other data. Thus each block matches with probability exactly 1/M, independently between disjoint blocks. If f=l h0 flag bits, the number of positive data+flag assignments per valid control choice is

    [2^{N+f} + 2^{N+f−2ml} (2^{2m}−2^{2m−w})^l]/2.

Conditional on at least one equal block, its nonempty parity flag is balanced. Selector multiplicities are binomial residue counts, computable in polynomial-bit integer arithmetic; invalid choices accept all data+flags. This shows why the obstruction is to semantic low-rank compression, not general exact counting.

The conclusion rules out a variable-branching algorithm whose leaves of depth at most c n rely on compressing an entire residual function to low sign-rank under any balanced split. It does not rule out arbitrary non-variable restrictions, arbitrary different partitions per term, or specialized counting (this very family is easy).

## 5. Intermediate grouped-radix construction

Before the modular bank, one can replace each distinct pair difference by a group of g=Theta(log N) disjoint pairs with the same positional weight and radix g+1. Random matching layouts ensure that for any fixed-data set of <=delta N, almost all matchings have every group touching <=g/4 fixed pairs, by the same union-bound proof with g large enough. In kept groups reserve one unfixed crossing pair and cancel fixed mismatches by assigning enough other free pairs differences +1 or −1; unused groups can be set to zero, and a discarded block forced nonzero. This already yields 2^{Ω((n/log n)^{1/4})} robust to linear-fraction fixing; for every fixed exponent below 1/4 the log loss can be absorbed. The modular bank above removes the logarithmic loss by supplying robust subset-sum coverage in O(w) pair positions. In the grouped case the match probability per digit is binomial(2g,g)/4^g, which also gives an exact count in polynomial arithmetic.

## 6. Audits, limitations, and prior art

Grouped-radix compiler: 65,536 exhaustive assignments, 3,670,016 exact gate indicators, exact count 51,184; 750 partially fixed split embeddings with 7,500 seed outputs. Modular compiler: 16,384 exhaustive assignments, 2,293,760 indicators, exact count 13,472. Finite nonopposite distinct-residue bank of 204 weights modulo 4,096 checked all 20,706 pairs for dissociation and 1,000 sampled 168-weight reservoirs for full coverage and exact subset witnesses. At data sizes 816 and 1,224, 80 partially fixed split embeddings and 800 seed outputs checked. These finite replays are not claims of exhaustive large-w bank construction; the general existence proof is mathematical. Lean kernel verifies generic bounded signed radix, ternary cancellation, modular exact quotient range and constant cancellation. Probability, combinatorial layout and external seed lower bound are not end-to-end Lean-formalized.

Hosted primary search for best-partition sign rank and robust threshold restrictions, plus Neon ongoing literature inquiry. No direct Google browser access, no absolute novelty claim, no new solution of the published fixed-split maximum sign-rank question. The lower bound exponent comes from the known Chattopadhyay–Mande theorem; the extension is robustness to every balanced split and arbitrary constant-fraction fixing, with a counting-easy family.
