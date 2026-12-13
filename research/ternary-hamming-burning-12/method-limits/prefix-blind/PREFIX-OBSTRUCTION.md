# Prefix-blind obstruction and suffix-sensitive sufficient condition for Tokushige's Problem 12

[Tokushige, EJC 32(3) P3.22, §3.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i3p22/pdf#page=8) asks for one ternary word W such that for each ordered center u_i the three symbol counts of W−u_i (mod 3) all differ from n/3 by strictly less than i. Here n=3k+1, k≥1. [Tanaka–Tokushige](https://arxiv.org/html/2508.17559) give general burning bounds, not this all-shift solution. The two statements below concern a method for seeking a witness; they neither solve nor disprove the conjecture.

## Exact prefix-blind min–max obstruction

For integer i≥1 put
$$
b(n,i)=3^{-n}\sum_{a_0+a_1+a_2=n, a_j\ge 0, |3a_j-n|<3i}
\frac{n!}{a_0!a_1!a_2!}.
$$
Let D be any law of W after reading only a prefix, including any support restriction from that prefix. Fix ranks i_1,…,i_t after the prefix. Draw their centers independently uniformly from the ternary cube, independently of W. Conditional on any W=w, all t difference words are independent and uniformly distributed. Thus the exact average over these ordered t-tuples of Pr_D[all t bands succeed] equals the product of b(n,i_j), and some deterministic extension achieves at most this product. Repeated centers are permitted as in Problem 12. For **one** next row, unrestricted minimax equality holds: uniform W gives b(n,i) for every fixed u. For prefix-supported laws the same upper bound holds but equality is not asserted. For several rows the product is an upper bound; there is no minimax equality claim.

There are at most (2i)^2 admissible triples because specifying the first two counts determines the last, and an interval of length 2i centered at the noninteger n/3 contains at most 2i integers. The maximum trinomial mass is attained at (k,k,k+1), since moving one unit from a count at least two greater than another strictly increases the multinomial coefficient. Standard two-sided Stirling and nonnegativity of relative entropy bound it by
$$
\frac{\sqrt{3k+1}}{2\pi k\sqrt{k+1}}\exp(1/[12(3k+1)])<1/k\le 4/n.
$$
In particular b(n,i)≤min(1,16i²/n). If the prefix length p=o(√n), an adversarial single next row with rank p+1 can drive success mass to o(1). This is not nonexistence for any selected extension. It rules out a constant acceptance guarantee by prefix-blind sampling, regardless of how far the prefix was compressed.

If D is invariant under simultaneous cyclic color shift, all coordinate marginals of W are uniform. For each fixed u, the mean of the unshifted match count is n/3. Averaging its variance under D over uniform u then gives exactly 2n/9, since the conditional squared discrepancy at each fixed W has that expectation (binomial variance). Some next row has variance at least 2n/9. This is a separate obstruction to dimension-uniform O(i) bounds for such laws when i=o(n).

Even a single coalesced class exhibits the issue. On a class of size L divisible by three, let suffix target colors occur L/3 times each, and uniformly permute a fixed output multiset with multiplicities M_0,M_1,M_2. Writing p_a=M_a/L, two match indicators of equal target a have covariance −p_a(1−p_a)/(L−1), and unequal targets a,b give p_a p_b/(L−1). Summation yields match-count variance (L²−ΣM_a²)/(3(L−1)), and balanced M gives 2L²/(9(L−1)).

## A positive suffix-sensitive criterion

Normalize each coordinate by subtracting its first center symbol, then group coordinate positions whose normalized prefix columns are identical. In each class retain a core of cardinality divisible by three and put at most two leftover positions in a residual set of size R. Suppose some assignment on the residual positions satisfies the prefix bands using residual mean R/3. Assign an independently uniformly balanced multiset to each core; then for every prefix row each core contributes exactly one third of its size to each shift. So the chosen prefix bands hold regardless of the permutations.

For each suffix row i choose one modal normalized symbol within each core and let s_i be the total number of core positions where its target differs from that modal symbol. For a fixed shift, relative to the modal reference, the core discrepancy is a sum of s_i differences of two matching indicators, each in [−1,1], with expectation zero. Reveal outputs only at these s_i positions, in any order. Conditional on previously revealed values, two different feasible choices at the current position can be coupled by drawing a uniform completion for the first choice, then swapping the current symbol with a uniformly chosen remaining position carrying the alternate symbol in the same core. The resulting law is uniform for the second choice (all reverse choices have equal multiplicity). Thus at most two summands change, by at most two each, and each Doob increment has absolute value at most four. Azuma–Hoeffding gives tail at most 2 exp(−a²/(32s_i)) for discrepancy of magnitude at least a when s_i>0. When s_i=0 the core discrepancy is exactly zero.

The fixed residual assignment contributes discrepancy at most 2R/3 in magnitude for each suffix shift. Therefore the sufficient condition
$$
i>2R/3 (i>p),qquad
\sum_{i>p, s_i>0}6\exp(-(i-2R/3)^2/(32s_i))<1
$$
guarantees a witness by the union bound over shifts and suffix rows. This is a genuinely suffix-sensitive bound exploiting few departures from class-modal symbols. It need not apply to arbitrary center lists: suffix rows may have s_i proportional to n even when there is only one prefix class, and growing p need not keep the residual size small.

The independent JavaScript fixture checks exact one- and multi-row averaging over all chosen small-center tuples for a nonuniform prefix-supported distribution, as well as the literal class variance. No Lean formalization or literature-priority assertion.
