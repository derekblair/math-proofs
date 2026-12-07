# Sharp density versus fresh-support core size, and pruned exact counting

December 7, 2026. This sharpens DenseAffineCube.md from a coarse O(δ^−2) estimate to the exact optimal relative density for every possible greedy core size, including a single exceptional size six. It also improves the concrete branch counting method. Not an unrestricted threshold-circuit result.

## 1. Exact concentration of a single fresh row

For r≥2 nonzero coefficients on independent fair Boolean variables, the probability that an affine form takes one of two designated values is at most

    p(r) = binom(r+1, floor((r+1)/2)) / 2^r.

After complementing the negative-coefficient variables all coefficients are positive, so the subsets attaining either of the two values constitute a family with at most two members on any maximal inclusion chain. The Lubell chain-counting inequality gives sum over those subsets of 1/binom(r,|S|)≤2. To maximize their number subject to that bound, fill the two largest binomial levels (or observe that replacing a member of a smaller coefficient level by an unfilled larger coefficient level weakens the chain-count constraint). Thus the number is bounded by the sum of the two largest coefficients, equal to the indicated coefficient of row r+1 by Pascal. Equal positive coefficients and two consecutive central sums attain the bound. This is classical two-level Littlewood–Offord/Sperner concentration; see the primary paper Concentrating Subset Sums, https://people.math.sc.edu/griggs/miller.pdf, specifically its two-point case.

The bound holds uniformly in all previously fixed variables through the translated constant term. Consequently the greedy fresh-support construction in DenseAffineCube.md with fresh sizes r_1,…,r_t≥2 and total h has

    δ <= product_i p(r_i).

## 2. Exact optimization over all positive fresh-size compositions

Write a_k=p(2k)=p(2k+1) for k≥1, a_0=1. Central binomial recurrence yields

    a_(k+1)/a_k = q_k = (2k+3)/(2k+4).

The q_k are increasing, starting q_0=3/4, q_1=5/6, q_2=7/8, q_3=9/10.

If r=2k+ε and s=2l+η and at least one is even, then the merged term is a_(k+l). Comparing products of q_0,…,q_(l−1) to q_k,…,q_(k+l−1) gives a_k a_l < a_(k+l), since k,l≥1 and each ratio increases strictly.

If both are odd, the merged term is a_(k+l+1). Unless k=l=1, exchange k,l so k≥2. The first two ratios q_k q_(k+1)≥(7/8)(9/10)=63/80>q_0. For each remaining factor q_i of a_l, i=1,…,l−1, compare it to q_(k+i+1)>q_i. Thus again a_k a_l<a_(k+l+1). The unique pair where merging reduces the product is (r,s)=(3,3): p(3)^2=9/16>p(6)=35/64.

If a composition has at least two parts and any pair except (3,3), merging strictly increases the product. If all parts are 3 and at least three exist, merge three into 9, since p(3)^3=27/64<p(9)=126/256. Therefore every maximizing composition is either the singleton (h) or exactly (3,3). The latter exists only at h=6, and is the unique optimum there. In particular

    max_{r_i>=2, sum r_i=h} product_i p(r_i)
    = p(h), h≠6;
    = 9/16, h=6.

The h=0 empty product is 1; h=1 cannot occur in the greedy process. This optimization is exact for arbitrarily large h, not a numerical fit.

## 3. Sharp structural density theorem

For any rational affine subspace of dimension d, parameterized by d original coordinates as in DenseAffineCube.md, every greedy fresh-support core H satisfies the sharp bound

    δ = |V∩{0,1}^n| / 2^d <= p(h) for h=|H|≥2 except h=6, where δ≤9/16.

Every bound is realizable: for h≠6 take one output coordinate f=sum of h bits minus floor(h/2), which has the indicated two central levels. The greedy process then exposes precisely h bits. At h=6 use two disjoint three-bit rows, each accepted on levels 1 and 2, giving 36 out of 64 inputs. Additional unconstrained free bits do not change density or h. For h=0 constant density one is attainable. These are sharp for the actual greedy-core size; they are not lower bounds on minimum vertex cover, and the exact-extremizer counting instances may themselves be easy.

As concrete consequences, relative density >3/4 forces h=0, relative density >5/8 forces h≤3, and relative density ≥1/2 forces h≤7, since p(8)=126/256<1/2 and p(h) is nonincreasing after the exceptional size. Thus at most 128 candidate branches suffice in the entire half-density regime. For δ→0, Stirling's formula gives p(h)~sqrt(8/(π h)), so the optimal asymptotic coefficient in the greedy core bound is 8/π rather than the former 9/2. It is achieved asymptotically by the same single central row, not claimed as a time lower bound.

## 4. Pruned exact counting

Do not enumerate every assignment on H. Order its fresh variables by the greedy selected-row sequence. Start with the empty prefix. At step i enumerate all 2^r_i assignments to the newly exposed bits for each surviving prefix, immediately discard those violating row i, and retain the rest. That row has no nonzero coefficient outside the prefix-plus-new domain. If B_i is the product of the integers binom(r_j+1,floor((r_j+1)/2)) through step i, at most B_i prefixes survive. The cost at step i is bounded by B_(i−1) 2^r_i = B_i / p(r_i), with inverse p(r_i) at most polynomial in d (the two central levels together have at least 2/(r_i+2) of the cube). All B_i are nondecreasing. Evaluate every remaining affine row on each final prefix; residual rows are unary or constant, so multiply allowed-bit counts independently as in the earlier theorem. The cost is therefore

    poly(input bits) * product_i binom(r_i+1, floor((r_i+1)/2)),

not merely poly(input)*2^h. It never loses to the unpruned bound. If each selected row introduces at most s bits and h is linear in d, there are t≥h/s steps; the prefix product is at most 2^h (3/4)^t, giving an exponential saving in h when s is constant. This is a per-affine-section algorithm, not a new unrestricted bounded-width SAT result. In the affine-flat counting framework one may choose this fresh-prefix bound, original-variable meet-in-middle, or pivot enumeration per query. No assertion that every generated flat has small core or manageable density.

## Verification and review

SharpFreshSupport.lean contains kernel-checked unbounded inequalities for ratio monotonicity, termwise product comparison, even/mixed parity merges, and odd merges for one index at least two, using explicit natural numerator/denominator multiplication. It also checks the exceptional (3,3) pair and (3,3,3) merge axiom-free. All unbounded lemma axioms are only standard propext and Quot.sound; no sorry or native_decide. The two-Sperner concentration and final greedy geometrical/algorithmic identification remain written, not end-to-end Lean.

Exact independent JS replay tests all 511 composition totals h=2…512 using numerator-only dynamic programming (common denominator 2^h), 1,500 synthetic affine constraints systems, 291 nonempty counts, 1,032,694 literal assignments, 30,832 expanded prefixes, and the explicit exact extremizers for h=2…18. All pass.

Independent authenticated Gemini 4 Neon XHigh interactive peer was asked only the public binomial composition problem (no unpublished files or solution). It completed a separate rigorous ratio proof with the identical unique maximum, the (3,3) exception 35/36, and triple merge ratio 7/6. Verified the calculations independently before accepting. No fallback model. Primary affine cube intersection context remains Melo–Winter arXiv:1712.01763 and Groenland–Johnston arXiv:1810.02729. No novelty or firstness claim, no unrestricted complexity conjecture resolution.
