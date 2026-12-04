# Exact threshold counting by the reachable score support of restrictions

**Results.** Exact deterministic counting for arbitrary integer top weights when most fibers of an input split have few distinct attainable scores. Those fibers are **certified**, not assumed: the rank of a moment matrix detects when to fall back. Two barriers delimit the method. Even on one affine threshold every equivalent affine representation can have exponentially many scores in **every** coordinate fiber. Moreover low-order score moments can agree across **all** sufficiently large coordinate restrictions of two elementary depth-two circuits whose acceptance counts differ substantially. This is not an unrestricted #SAT algorithm or a circuit lower bound.

## 1. An exact, support-sensitive algorithm

Let the score on n Boolean inputs be

    S(x,y) = sum_{i=1}^m w_i T_i(x,y),
    T_i(x,y) = [u_i·x + v_i·y >= theta_i].

We count S>=theta, with a non-strict integer threshold; no bounded-magnitude top-weight assumption. We may also replace the top threshold with any given efficiently evaluable Boolean function of the exact score (or of score and y). Input weights, including bottom gate weights, have bit length at most b, after ordinary rational scaling if required. Let x have k bits, y have n−k bits, and let B_s be the number of y for which {S(x,y):x} contains more than s distinct values. The algorithm runs in

    poly(n,m,s,b) * [ 2^max(k,n−k) *
       sum_{d=0}^{min(2s,m)} binom(m,d) (O(n))^d
       + B_s 2^k ].

An ordinary coordinate split and a cutoff s suffice; the set of bad y is not an input. For a balanced split, polynomially many gates, and s=o(n/log n) with no exceptions, this is 2^(n/2+o(n)) times a polynomial in the encoding size. A sufficiently small constant multiple s=c n/log n still gives an exponential saving. With s constant, it is O*(2^(n/2)) when there are no exceptions. The promised regime is **per fiber**: the union of their supports can be exponentially larger, their actual score labels may differ and need not be known, and the bottom coefficient vectors can span high dimension on either side. This parameter is not an invariant under circuit rewrites, and no runtime is claimed to beat all alternatives for every such circuit.

### All moments batched by dominance

The exact moments M_j(y)=sum_x S(x,y)^j for 0<=j<=2s can be computed for all y together. Introduce the formal exponential generating variable z. For Boolean T_i one has

    exp(z S(x,y)) = product_i [1 + (exp(w_i z)−1) T_i(x,y)].

Working modulo z^(2s+1), only subsets I with |I|<=2s contribute. Compute each truncated coefficient vector in factorial-scaled form (the multiplication rule uses binomial coefficients, so all arithmetic is integral). Its monomial in gates is multiplied on fiber y by

    C_I(y) = number of x for which all T_i(x,y)=1 for i in I.

For fixed I, compute C_I(y) by batch offline dominance: the point for x is (-u_i·x)_i, the query threshold for y is (v_i·y−theta_i)_i, and inclusive coordinatewise <= is exactly simultaneous satisfaction. One elementary divide-and-conquer sorts all current points and queries on the first remaining axis, with points preceding queries in a tie. Recurse on the two halves on the same axes; for cross pairs, only left points against right queries can contribute, and their tested coordinate can be dropped. For zero remaining axes simply count all admitted points per query. Each same-axis recursion has logarithmic depth; induction over dropped axes gives O_d(T log^(d+1)(2T)) for T total points and queries, with constants bounded by c^d for a numerical c (the recursion uses the same operations at every dimension). The extra factor log T is polynomial in n. Counts and partial scores have bit size polynomial in n,m,s,b; use exact bit arithmetic. Summing the subset contributions gives the stated first term.

### Rank, reconstruction and safe fallback

The (s+1)×(s+1) Hankel matrix H=(M_(i+j))_(0<=i,j<=s) is a weighted Gram matrix of Vandermonde vectors at the distinct realized scores, with their strictly positive integer multiplicities. Its rank is min(s+1, number of distinct scores): columns for distinct nodes are Vandermonde independent up to dimension s+1, and positivity prevents cancellation in the Gram matrix. Full rank certifies the fallback branch. Otherwise, if r=rank H, let P be the monic polynomial of degree r whose coefficient vector satisfies

    sum_{j=0}^{r-1} P_j M_(i+j) = −M_(i+r)  for i=0,...,r−1.

The leading r×r Hankel matrix is nonsingular. The polynomial with roots precisely the realized scores solves the system, so uniqueness proves that this is the recovered polynomial. Its roots are distinct integers. Standard exact real-root isolation suffices: use a Sturm chain, starting with the known absolute bound sum_i |w_i|, and bisect on half-integer endpoints, dropping every interval with zero roots. With fraction-free polynomial computations the bit cost is polynomial in degree and input size. Integer values are separated by at least one, so there are O(r log(2+sum |w_i|)) occupied interval nodes. Solve the Vandermonde equations using the first r moments for the positive integer multiplicities. Then count the roots on the accepting side with these multiplicities. Each exceptional fiber is evaluated explicitly, proving the second term and eliminating any promise dependence in correctness.

The moment recovery is the classical Prony mechanism; the threshold-circuit feature is the batched dominance evaluation and certified fiber-specific interpretation, not a claim to have invented moment reconstruction. Related prior algorithmic context: [Bentley, multidimensional divide-and-conquer](https://doi.org/10.1145/358841.358850); [Plonka and Tasche, Prony methods](https://doi.org/10.1002/gamm.201410011); [Probabilistic rank for threshold #SAT](https://doi.org/10.4230/LIPIcs.MFCS.2025.67); [Chen–Tal–Wang](https://eccc.weizmann.ac.il/report/2026/039/). Unlike acceptance-probability estimation, no rounding or promise gap is used.

### Exact combinations with a common split

For several scores on the same split, encode their vector into one integer by mixed radix, using radices larger than the full known coordinate ranges and subtracting fixed minimum offsets. This only changes integer scalar top weights, with total bit length polynomial for polynomially many component circuits. If the supports for a given y have cardinalities s_1(y),…,s_t(y), the joint support is at most their product and can be smaller. Apply the certified algorithm to the encoded score and decode each recovered point before evaluating any given Boolean combination of the original top thresholds, including AND or XOR. This is not a lower-bound transfer: circuits must have a suitable common split, and the fallback cost is still present.

## 2. Reweighting cannot always force sparse fibers while keeping the bottom gates

Take ODD-MAX-BIT with empty assignment rejected and the highest set bit accepted precisely when its index is odd. Use projections for the bottom gates. For **every** affine threshold representation of this same Boolean function on those projections, the realized affine score takes at least 2^ceil(k/2) distinct values on **every** k-dimensional coordinate subcube.

To prove it, absorb the constant into threshold theta'>0 (evaluate at all zeros). The sign of each odd coefficient is positive and each even coefficient negative. For the first odd bit compare its singleton to the zero assignment. For any subsequent odd bit toggle it while the immediately preceding even bit is set; rejection becomes acceptance. For an even bit the preceding odd bit gives the opposite switch. Let a_i=|w_i|. For i odd, the test vector with i and all smaller even bits set obeys a_i−sum_(j<i, j even)a_j >= theta'. For i even, i plus all smaller odd bits obeys −a_i+sum_(j<i, j odd)a_j < theta'. Apply both inequalities at adjacent indices. If i is odd and i>1, the preceding even test implies a_(i−1)>sum_(j<i−1, j odd)a_j−theta', and the odd test at i has to outweigh a_(i−1) and all earlier even bits plus theta'. Thus a_i>sum_(j<i, j odd)a_j. If i is even, the preceding odd test implies a_(i−1)>=theta'+sum_(j<i−1, j even)a_j, so the even test at i gives a_i>sum_(j<i, j even)a_j. The first odd coefficient is nonzero. Each parity subsequence is therefore strictly superincreasing in magnitude. In any subcube, at least ceil(k/2) free variables have one parity. Fix all other variables and vary just that subsequence: every subset sum differs, since its largest differing summand dominates.

The exponential coefficient magnitude of ODD-MAX-BIT is classical; see [Beigel's decision-list weight bound and context](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2022.52). Here the conclusion is exponential **score cardinality on every coordinate fiber** for every reweighting with fixed literal bottom features. A different bottom representation is not ruled out, and ODD-MAX-BIT itself is easy to count.

## 3. An exact moment-oracle ambiguity on all large coordinate subcubes

Let h be the Hamming weight of the n-bit input and define two scores E(h)=h+(h mod 2) and O(h)=h+1−(h mod 2). They use the same Hamming-threshold bottom gates [h>=i]. E gives weight 2 to odd i, O weight 2 to even i plus a constant 1 (a common constant gate can be included). The common top test can be score>=t.

On any subcube with k free bits and a fixed ones among the other inputs, the raw scores are the Hamming weights of those k free bits plus the fixed contribution a and a single extra bit, set uniquely to make the total even for E or odd for O. The mapping onto that parity class of k+1 free-or-extra bits is a bijection. Consequently the difference of multiplicities at score a+j is (-1)^(a+j) binom(k+1,j). For each 0<=d<=k,

    sum_j (-1)^(a+j) binom(k+1,j) (a+j)^d = 0,

by the (k+1)st finite-difference identity on polynomials of degree at most k. So the first k raw moments plus the mass agree on **every** k-free coordinate restriction. In particular, an adaptive black-box method with access only to raw moments of degree at most d on coordinate subcubes of dimension at least d cannot distinguish the two circuits. Yet for any 1<=t<=n+1 their whole-domain accepting counts differ by (-1)^t binom(n,t−1), using Pascal's identity to telescope the alternating tail. Near the center the absolute discrepancy is Theta(2^n/sqrt(n)).

This is a restriction on the proposed summary information, even when it is returned exactly on many chosen restrictions. It is not a barrier to algorithms inspecting the circuit, using other data, or probing smaller or noncoordinate cells.

## Verification and remaining target

The independent replay checks 1,645 subset dominance batches, 248 score fibers (162 reconstructed and 86 certified exceptions), 1,720 exact moments, signed coefficients extending beyond machine words, 30 exact ties, 7,650 ODD-MAX-BIT subcubes and assignments, and 6,880 masked moment equalities and distinct accepting tails. Lean kernel checks cover the local two-atom variance, weight constraints and finite-difference identities; the general runtime and all-fiber arguments are written. The literature check used public primary sources; actual Google browser initialization failed. No priority claim. The unrestricted problem still needs a structural mechanism that does not assume sparse exact scores or infer the threshold count solely from short raw-moment summaries.
