## Exactness

1. A positive 3-full number is uniquely m=a³b⁴c⁵ with b,c squarefree,
   gcd(b,c)=1. Group prime valuations modulo 3: residual valuation
   is 0,4,5 for residue 0,1,2, respectively. Squarefree positivity
   and coprimality of b,c make each prime's remainder unique.
   Enumerate b,c by exact powers and a up to floor of the integer
   cube root of floor(X/(b⁴c⁵)). Assign disjoint chunks of each
   a-range to jobs. Skip m=1 only in the forward direction (n=0).
2. If n modulo p² is nonzero but divisible by p, then v_p(n)=1
   and n is not 2-full. Apply this test for fixed primes up to 97.
3. Let B be the least integer ≥2 with B⁵≥X+1. Form the exact
   squarefree product P of primes in (97,B]. For each batch
   build the balanced product tree on survivors n. At its root,
   calculate P modulo the root product, then recursively reduce
   that remainder modulo each child. Each leaf remainder is
   exactly P mod n by divisibility of child products into their
   parents. This does not require batch entries to be coprime.
4. Compute g=gcd(P mod n,n). Its prime factors are exactly the
   primes from (97,B] dividing n, each to exponent one. Thus
   g² divides n iff every such exponent of n is at least two.
   On success divide by g², then repeatedly exact-divide further
   gcds with g until none remain. Strip all remaining primes ≤97;
   their valuations were already certified.
5. The residual R≤X+1 has all its prime factors >B. If it had
   five prime factors counted with multiplicity, their product
   would be >B⁵≥X+1, contradiction. With at most four, the allowed
   2-full exponent multisets are empty, (2), (3), (4), (2,2).
   Equivalently R is a perfect square or perfect cube. GMP exact
   predicates determine these properties. No probabilistic
   factoring, probable primality, or floating-point threshold
   occurs anywhere in the census. Residual.lean kernel-checks the
   finite exponent-pattern lemma, not the executable/census.
6. For accepted inputs X≤10²⁷, m<X+1≤10²⁷+1, and all powers in
   the job generation fit unsigned 128 bits. The fifth-power
   search check uses a fixed upper endpoint four million, whose
   fifth power also fits. Heap-free GMP arithmetic handles the
   potentially far larger product trees; conversion back to 128
   bits is guarded.

