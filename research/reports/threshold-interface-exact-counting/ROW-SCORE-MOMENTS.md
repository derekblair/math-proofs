# Exact counting when most rows have small integer score support

This is an instance-sensitive algorithm for `THR ∘ THR`, not a worst-case algorithm for that circuit class. It is independent of the rank of the bottom threshold weights. No literature priority or circuit lower bound is claimed.

## Statement and bit complexity

Split the n input bits into a left assignment x (a bits) and a right assignment y (b bits). Write the m bottom gates as g_i(x,y) = [u_i(x) + v_i(y) ≥ θ_i] and the top score as s(x,y) = Σ_i w_i g_i(x,y), absorbing the constant into the acceptance predicate. All weights and thresholds are signed integers of at most L bits. Let k ≥ 1 and let F be the number of x for which {s(x,y) : y ∈ {0,1}^b} has more than k scores. For each of these F rows, count directly; the algorithm finds them without assuming a promise. For all other rows recover the full score histogram and evaluate any polynomial-time acceptance predicate of the integer score.

The time is bounded by
```
(2^a + 2^b) ((m+1)(n+1))^O(k) poly(n,m,k,L)
+ F 2^b poly(n,m,L).
```
In a balanced split, m,L polynomial in n, k=o(n/log n), and F=2^o(n) give 2^(n/2+o(n)) time. The distinct score sets may be different per row. For example, left-row scores formed by weighted left bits with weights 2,4,8,… plus one unit-weight right bit have support two per row but exponential global support.

1. For each j≤2k, compute the multilinear polynomial for s^j in the m bottom gate outputs by expanding one factor at a time and replacing repeated Boolean variables by a single copy. There are at most (m+1)^(2k) supports I of all degrees at most 2k. For any I, a right assignment contributes the point (-v_i(y))_{i∈I}; a left query is (u_i(x)−θ_i)_{i∈I}. The number of points below that query is exactly the sum over y of the Boolean product for I. The empty support contributes 2^b. Preserve repeated points, and sort points before queries on ties. Batch closed dominance counts via median divide-and-conquer: recurse on pairs confined to the same half, count left-data/right-query pairs with the current coordinate dropped, and discard right-data/left-query pairs. For N=2^a+2^b records and dimension |I| this costs at most N(O(log N+1))^(|I|+1) operations up to polynomial factors. Sum the weighted counts to obtain all per-row moments M_j(x)=Σ_y s(x,y)^j.
2. For a row with r distinct scores, the (t+1)-square Hankel matrix H_t = (M_{i+j})_{0≤i,j≤t} is the Gram matrix of polynomial evaluation up to degree t, weighted by positive multiplicities. Over the rationals its quadratic form vanishes exactly for polynomials vanishing on all row scores, by nonnegativity of squares. A nonzero polynomial of degree≤t cannot vanish at r>t distinct points, and the monic product of the r linear factors works when t≥r. So the first singular H_t is H_r. If H_k is nonsingular, this row goes to fallback. For r≤k, solve H_{r−1}c=−(M_r,…,M_{2r−1}) for the nonleading coefficients of that monic product. These are the first r equations for H_r times the coefficient vector; the actual root product satisfies them, and the system is invertible.
3. Isolate the roots on the known integer score interval using exact Sturm counts at half-integer boundaries and bisection, then solve the Vandermonde system to recover multiplicities. All root positions are integers, and the polynomial is square-free. Each moment has O(b+k(L+log(m+1))+1) bits; exact fraction-free linear algebra and polynomial-bit-complexity Sturm/subresultant methods take polynomial time per row. For the bisection, at most r nonempty intervals survive each bit level of the score range. For rows above the cap, evaluate all right assignments directly.

## The scalar moment budget is sharp

For d≥2 let w be the Hamming weight on d−1 input bits and p=w mod 2. Form two score functions s_e=w+p and s_o=w+1−p. They are top scores of depth-two threshold circuits: w=Σ_j[w≥j] and p=Σ_j (−1)^(j+1)[w≥j], where j ranges from 1 to d−1. Any offset can be implemented with a constant gate or absorbed into the top threshold.

By Pascal's identity, the histogram for s_e consists of the even-index binomial masses C(d,i), and that for s_o consists of the odd-index masses. Indeed each w contributes C(d−1,w) to the unique even or odd member of {w,w+1} respectively. Their signed difference at i is (−1)^i C(d,i). The d-th finite difference of a degree less than d polynomial vanishes, so the histograms have identical moments through degree d−1. Yet for every 1≤T≤d their threshold tail counts differ by (−1)^T C(d−1,T−1), by telescoping Pascal's identity.

* With d=2k−1 and k≥2, both rows have k scores, so degree 2k−1 can be necessary to recover the threshold count even with the promise. It suffices: find r as the rank of H_{k−1}, then use moments up to 2r−1 to recover the histogram.
* With d=2k, the rows have k+1 and k scores; degree 2k can be necessary to certify the cap without the promise.

This is a limitation of an algorithm given only these scalar moments, not a lower bound for general algorithms inspecting the input circuit.

## Verification and scope

Run `node row-score-moments-replay.js`. The exact BigInt reconstruction, including Sturm root isolation, matches brute-force enumeration on 450 seeded circuits, 3,360 rows and 15,116 batched orthants. It recovers all 2,326 certified histograms and all 1,034 fallback classifications. The replay includes 50 circuits with ~130-bit weight scales, and checks the parity construction at all degrees 2 through 22. `lean RowMomentEnergy.lean` (Lean 4.34.1) checks the generic integer quadratic-energy noncancellation lemma, with only propext and Quot.sound; the full Prony algorithm, complexity, and circuit application are not formalized. There is no bound here guaranteeing few fallback rows on arbitrary circuits.

For background see [Kunis, Möller, and von der Ohe on Prony recovery](https://www.numdam.org/item/10.5802/smai-jcm.53.pdf), [Bentley's multidimensional divide-and-conquer](https://doi.org/10.1145/358841.358850), [Williams on algorithms for circuits with threshold gates](https://theoryofcomputing.org/articles/v014a017/v014a017.pdf), and [2026 approximate-counting work](https://eccc.weizmann.ac.il/report/2026/167/). This result neither resolves unrestricted SAT or #SAT for threshold circuits nor separates any complexity classes.
