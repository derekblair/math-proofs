# Sub-enumeration search for consecutive k-full integers

**Theorem.** Fix an integer k ≥ 2. Given X in binary, find the least positive n with n+1 ≤ X for which both endpoints are k-full, or certify that none exists in that range. A deterministic algorithm uses soft-O(X^(2/(2k+1))) bit operations and soft-O(X^(1/(2k+1))) working bits. One may instead stream all hits, each at most twice, within the same bounds excluding output. In particular, the symmetric cubefull variant of [Erdős #366](https://www.erdosproblems.com/366) takes soft-O(X^(2/7)) bit operations, below the cube-root enumerating approach in [BATCH.md](BATCH.md). The mixed two-full/three-full orientation is not covered by this exponent.

## 1. Unique representation and thresholds

An integer is k-full when every prime that divides it occurs to at least the kth power. It then has a unique form A u^k with kernel A = product of b_r^(k+r), 1 ≤ r < k; the b_r are squarefree and pairwise coprime. Indeed, an exponent that is nonzero modulo k must be at least k+r for its representative r. Remove that contribution and absorb the remaining multiple of k into u. Do not require u to be coprime to the b_r.

Let Y(T) count kernel tuples up to product T, allowing non-squarefree b_r and overlaps for this upper bound. Fix the b_r for r≥2 and count b_1 using its (k+1)st root bound. The resulting product of sums of b_r^(-(k+r)/(k+1)) converges, so Y(T)=O_k(T^(1/(k+1))). The same estimate applies to the number of recursion prefixes in lexicographic tuple enumeration, since every prefix has a completion with all later entries 1. Tests of coprimality can only reduce the traversed tuples.

Set T=floor(X^((k+1)/(2k+1))). For both kernels ≤T, the algorithm stores only O_k(T^(1/(k+1))) kernels and examines at most O_k(T^(2/(k+1))) ordered pairs. Squarefreeness in this list can be pre-sieved through T^(1/(k+1)). If at least one kernel exceeds T, only the corresponding endpoints are enumerated. Partial summation or dyadic decomposition gives
```
sum_{T<A≤X} (X/A)^(1/k) = O_k(X^(1/k) T^(-1/(k(k+1)))).
```
This holds even in the superset counted by Y, since its exponent 1/(k+1) is less than 1/k. Generating the kernel tuples themselves costs at most soft-O(X^(1/(k+1))). At the chosen T the pair-count term and the endpoint-count term both have exponent 2/(2k+1).

## 2. Both kernels small: recover the pure-power bases without enumerating them

For each ordered pair A,B solve B q^k − A p^k = 1 with positive p,q and B q^k≤X; noncoprime A,B can be skipped. Put α=(B/A)^(1/k), Q=floor((X/B)^(1/k)). For any solution gcd(p,q)=1, and factorization of the difference of kth powers gives
```
0 < α − p/q = 1 / [A q^k (α^(k−1) + α^(k−2)(p/q) + ... + (p/q)^(k−1))].
```
Since A α^(k−1)=A^(1/k)B^((k−1)/k)≥1, the error is at most 1/q^k. Check q=1 and q=2 with direct exact kth roots. For k≥3 and q≥3 the error is at most 1/(3 q²). For k=2, the case A=B=1 has no positive solution. Otherwise Aα=√(AB)≥√2, and p/q=α√(1−1/(Bq²))≥(4/5)α when q≥3. Thus A(α+p/q)≥(9/5)√2>5/2, giving error less than 2/(5 q²). Take S=16Q² and compute the exact rational approximation β=floor(Sα)/S using integer kth root of floor(B S^k/A). In either case |β − p/q|≤2/(5 q²)+1/(16 Q²)<1/(2 q²). By Legendre’s continued-fraction criterion, p/q is a convergent of β. Compute rational convergents by Euclid up to denominator Q and check the original integer equation. Each pair costs only polynomially many bit operations in log X for fixed k, without assuming a routine for arbitrary Thue equations. The strict error prevents any issue at the alternative finite expansion of a rational.

## 3. At least one kernel large: test only its neighbors in batches

Set C=floor(X^(1/(2k+1)))+1 and P=product of primes ≤C. Use product/remainder trees for batches of O(C) endpoint-neighbor records. Each record asks for residues of P modulo the candidate neighbor and the k−1 factors b_r. With g=gcd(P,b_r), gcd(b_r/g,g)=1 exactly when b_r is squarefree: a repeated prime would be at most X^(1/(2(k+1)))≤C. The gcd in the tuple enumeration already handles overlaps.

For a neighbor N, compute g=gcd(P,N), require g^k to divide N, and divide out every remaining factor supported on g. Its rough cofactor has prime factors >C. Since C^(2k+1)>X, this cofactor is k-full exactly when it is 1 or a perfect power with exponent at least k. If a k-full rough cofactor has two distinct prime factors, their total exponents are at most 2k, forcing both exponents to equal k, hence a kth power. Three distinct prime factors are impossible for k≥2. Conversely a perfect power of exponent at least k is always k-full. Root checks therefore suffice without factoring. (This argument also works for the earlier cube-root batching method.)

The prime product, one batch, the small-kernel list, and their fast arithmetic trees take soft-O(C) working bits. Fast multiplication and division make each full batch cost soft-O(C) bit operations; one partial batch adds at most soft-O(C). A hit with two large kernels can be seen twice. For the stated least-witness problem retain only the smallest found. No output-size or deduplication assumption enters that bound.

## Replay and scope

Run `node symmetric_kernel_cf.js`. The exact BigInt control passes 8,255 checks: brute binomial and literal valuation-sieve comparisons for k=2,3,4,5, plus constructed positive controls. Of these, 205 positive checks go through the denominator≥3 convergent path. For X=10^15 and k=3, it enumerates 192 small kernels, tests 21,643 coprime ordered kernel pairs and 116,792 oriented large-kernel neighbors, and finds no hit, agreeing with the full endpoint enumeration. Run `node symmetric_kernel_cf.js 1000000000000000 3` to reproduce. This is a theoretical bit bound with a reference replay, not a claim of measured wall-clock superiority, a new cutoff, the best possible exponent, a Lean proof, or an answer to the unbounded variant.
