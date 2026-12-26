# Output-sensitive exact matching for wide integer and sparse large-group labels

Dec. 6, 2026. This note develops a deterministic, output-sensitive wrapper around the new exact modular matching/witness backend of Dave Goel, [arXiv:2612.04427v1](https://arxiv.org/html/2612.04427v1), Proposition 3.1 and Theorem 1. Its deterministic time bound uses the recent cited commutative permanent lower bounds (preprints, not independent proof here). We do not use Ran Raz's separate Dec. 3 noncommutative lower-bound preprint [ECCC TR26-359](https://eccc.weizmann.ac.il/report/2026/359/) as a substitute for commutative PIT. This is not a general binary-weight exact-matching subexponential algorithm, nor a solution of polynomial-time Exact Matching or P vs NP.

## 1. An adaptive exact target algorithm with no support promise as input

Let G have n even vertices and integer edge weights w(e), including negative weights of arbitrary binary bit-length. Let t be an exact target, W={w(M): M is a perfect matching}, and K=|W|. Let B be a known bound such that every nonzero absolute difference |w−t|, w∈W, is strictly below 2^(B+1); e.g. use the bit length of n/2 times the maximum absolute edge weight plus |t|.

Assume a deterministic modular matching oracle returning an actual perfect matching or certifying nonexistence for the requested sum in Z/pZ. Goel supplies this for any p with encoding expansion polynomial in n,p; the strong commutative permanent bound gives deterministic time

    D(s) = exp2(exp2(O(sqrt(log s) loglog(s+2)))), s=poly(n,p),

including recovery via deletion self-reduction.

Algorithm (the set F stores **full integer weights**, not residues):

1. Start F empty; enumerate primes in increasing order, skipping those dividing any nonzero difference f−t for f∈F.
2. Query a matching of weight t modulo the smallest next unskipped prime p.
3. If the oracle says NO, return NO (an exact matching would also satisfy the congruence). Otherwise recover its matching M and compute the original signed weight w(M).
4. If w(M)=t, return the exact matching. Otherwise add this full weight to F and return to step 1.

The previous query prime is now skipped, so the prime index increases automatically. A returned false weight cannot equal any previously recorded false weight: congruence would mean p divides that previous difference, contrary to the skip test. Thus after at most K+1 modular queries the algorithm terminates, with no prior knowledge of K. The only possible false weights are realized by actual perfect matchings. A nonzero |d|<2^(B+1) has at most B distinct prime divisors (their pairwise coprime product divides |d| and is at least 2^count). Consequently at most KB primes are excluded across the entire run; the largest queried prime is at most the (KB+1)-st prime, O((KB+1)log(KB+2)). We do not factor differences: test divisibility of candidate primes by the stored integers. Prime generation and modular arithmetic cost polynomial in n, input bit length and K.

Let L be the bit length of the input (including t) plus two. Under Goel's stronger PIT rate the total deterministic time is bounded by

    exp2(exp2(O(sqrt(log(L+K+2)) loglog(L+K+4)))).

The polynomial factor from K modular witness queries and prime enumeration is absorbed. In particular, for polynomial-bit input and K≤2^{o((log n)^2/(loglog n)^2)} (e.g. n^C or 2^{(log n)^{2−δ}} for fixed δ>0), this is 2^{n^{o(1)}}, even for original weights exponentially larger than the graph. With the weaker cited permanent bound one instead gets exp2(exp2(O((log(L+K+2))^{3/4}))).

This output-sensitive dependence differs from the 2025 [El Maalouly et al. paper on ℓ-th smallest perfect matchings](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/html/LIPIcs.ESA.2025.19/LIPIcs.ESA.2025.19.html), Theorem 9, whose unconditional n^{O(ℓ)} algorithm is better for a small number of distinct weights below the target. We can dovetail it for small ℓ. Our bound is useful when total support grows yet its logarithm remains within the above range; it does not uniformly dominate the earlier algorithm.

## 2. Enumerating all distinct exact weights without knowing K

This variant uses the same modular feasibility/recovery subroutine with an allowed residue set A rather than one residue. This follows directly from Goel Proposition 3.1 by summing the coordinate polynomials P_gamma over gamma∈A. Each perfect matching contributes a signed monomial in its own edge variables, and distinct matchings have distinct monomials, so the coefficients remain in {−1,0,1}; no cancellations occur. The expanded circuit size is still polynomial in n,p. A witness can be recovered by removing edges greedily whenever feasibility survives.

Start with S empty, storing one exact witness per realized weight. At each round consider the first |S|B+1 primes, now using B bounding differences between *any* two feasible weights. For each p test whether any matching weight has residue not in the set {s mod p:s∈S}. If such a matching exists, obtain the original weight, add it to S (it is necessarily new), and restart the round. If all tests are negative, terminate.

Proof of completeness: if w∈W is still missing, the nonzero differences w−s over s∈S collectively have at most |S|B prime divisors. One of the tested primes avoids every difference, so w has a residue outside the known set, contradicting the negative result. Each successful round adds one new value and the last round certifies completeness, hence at most K+1 rounds and O((K+1)^2 B) modular feasibility/recovery calls. The largest tested prime has the same order as in section 1, and all extra work is polynomial in L,K, so the same asymptotic display holds. This returns the full support and an explicit witness for every attained weight, not the number of matchings of that weight. It can answer any subsequent predicate of the weight vector or optimize an arbitrary supplied efficiently evaluable nonlinear objective over that support.

An RP modular decision backend instead yields a randomized one-sided-error version with polynomial running time in L,K and failure probability bounded by an arbitrarily small constant. Verify every positive witness; assign the j-th adaptive oracle call error budget proportional to 1/(j(j+1)) and amplify/self-reduce with the corresponding logarithmic repetition. An exact-target YES is never asserted without a literal witness. This randomized observation uses the established modular matching RP backend, not the permanent lower bounds.

## 3. Many arbitrary signed integer coordinates; exponentially large group order

For labels in Z^d, choose R bounding each coordinate of every total weight and desired target in absolute value. The signed packing

    pack(a)=sum_{i=0}^{d-1} a_i b^i,   b=2R+1

is additive. It is injective on [-R,R]^d: if two vectors differ, each difference digit has absolute value <b; the first nonzero digit cannot be divisible by b after removing the lower zero digits, whereas equality of packed numbers would require divisibility. The encoded bit length is O(d log(2R+1)), polynomial in explicit input size. Thus both algorithms extend to arbitrary growing dimension and wide integer coordinates when the number of distinct attainable **vectors** is favorable; no rank assumption or support size needs supplied. Recompute the vector from each witness instead of relying on a signed-digit inversion algorithm.

For binary-encoded finite abelian groups Gamma=prod_{i=1}^d Z/q_iZ, take canonical nonnegative integer representatives of edge labels, and enumerate their **lifted** integer vector sums. Reduce each lifted witness modulo q_i and deduplicate the resulting group values. If h=n/2 and K_Gamma is the number of distinct reachable group values, each residue has at most h possible lifted values per coordinate: the coordinate sum is <h q_i, and it is determined by its residue and its quotient in {0,...,h−1}. Therefore

    K_lift <= K_Gamma h^d.

The actual complexity depends on K_lift, often far smaller than this bound. For bounded rank and polynomial or sufficiently slow quasi-polynomial reachable group support, the algorithm remains deterministic 2^{n^{o(1)}} under the cited bound, even when |Gamma| is exponential and its explicit cardinality is unavailable. For general growing rank the stated bound remains sufficient, not necessary. No nonabelian group claim.

The direct specialization of Goel's Proposition 3.1 also yields the following growing-rank regime without sparse support assumptions: d exact bounded edge-color quotas can be encoded in (Z/(n+1)Z)^d. Its circuit log-size is O((d+1)log n), so the strong bound gives

    exp2(exp2(O(sqrt((d+1) log n) log((d+1)log n)))).

Consequently d=o(log n/(loglog n)^2) still yields 2^{n^{o(1)}}. This is a direct parameter substitution of the published construction, not an independent new PIT theorem.

## 4. Vertex-disjoint cycle collections with exact vector labels

The weight-preserving reduction of El Maalouly–Haslebacher–Taubner–Wulf (ESA 2025 Lemma 16) extends this support-sensitive bound to collections of pairwise vertex-disjoint cycles. Their construction in fact preserves the entire support for arbitrary additive integer/vector labels; conservativeness of scalar weights is not needed for this direction alone.

For each original vertex v introduce v1,v2 joined by a zero-label edge. For each edge e={u,v} add a private four-vertex chain a,b,c,d, put the label of e on its middle edge b−c, and attach a to both u-slots and d to both v-slots (all other labels zero). A perfect matching uses either a−b and c−d (the original edge unused), or b−c with one attachment at each end (the original edge used). These are the only cases by degree-one constraints at a,b,c,d. At every original vertex its two slots are either paired together or each matched to a different used incident edge. Thus the projected selected original edge set has every degree zero or two and is a collection of vertex-disjoint cycles, including the empty collection. Conversely such a collection lifts independently by assigning its two incident selected edges to the two slots at each used vertex. This may give several matching witnesses per collection, but it preserves their additive labels exactly and hence preserves the number of **distinct** attainable sums. Apply the same adaptive target or enumeration algorithm to the graph of order 2n+4m, then read back the middle edges. The local gadget degree equations are Lean checked and the full support was separately enumerated on 80 literal fixtures (7,793 source edge subsets and 5,824 matching witnesses). This does not enforce a single spanning Hamiltonian cycle; the number of connected components is not determined by these additive labels.

## 5. Why the sparse-support qualification is necessary for this wrapper

Take r disjoint four-cycles, each with alternative perfect matching weights 0 and 2^j for j=0,...,r−1 (place the special weight on a single edge). Add one more four-cycle with alternative weights 0 or 2^r+1. Put N=2^r. The attainable sums are exactly {0,...,N−1} ∪ {N+1,...,2N}; target N is missing, but for every modulus 2≤p≤N, the attainable sum N−p is congruent to N. Thus any modular feasibility strategy that can certify NO only through one negative congruence must eventually use modulus>N on this instance, even if it adaptively stores arbitrary earlier witnesses. The graph has 4(r+1) vertices and polynomial-bit labels. This is a limitation of this modular-rejection wrapper, not a complexity lower bound for all algorithms.

## 6. Verification and scope

- `ModularWitness.lean`: proves the pairwise-coprime product/divisor bound, union cover count, existence of a fresh modulus, signed modular congruence, distinct-witness invariant, unknown-weight separation and completeness of the support-enumeration certificate, using Lean Std.
- `SignedRadix.lean`: proves additive/subtractive packing for arbitrary equal-length integer vectors, uniqueness of zero bounded-difference representation, quotient bound and quotient/residue injection for group lifts, and cycle-collection attachment gate arithmetic.
- `replay.cjs`: independent small-graph literal matching enumeration versus modular-residue dynamic programming with witness recovery; tests the wrapper not the asymptotic PIT oracle. 720 scalar target tests, 150 wide-vector target tests, 3,313 modular query calls including vectors; 52 support-enumeration fixtures (321 weights, 5,041 queries); 24 wide-group lift fixtures (74 lifted values, 67 group values, 7,322 queries); 753 vector witness checks, 32,751 modular-gap checks, and 80 literal disjoint-cycle support reductions (305 distinct supports, 5,824 matchings, 7,793 source subsets). No randomized computation in proof. Both Lean files checked with Lean 4.36.0, standard axioms only, no sorry or native_decide. General graph/PIT/runtime composition is a written argument using cited results, not end-to-end Lean.

Literature search inspected Goel's current preprint, the 2025 ℓ-th matching paper and the recent Raz noncommutative result. Actual Google browser access unavailable (native browser pipe missing), so no novelty or priority claim. This is a scoped conditional extension and must not be presented as general polynomial-time or deterministic subexponential binary exact matching.
