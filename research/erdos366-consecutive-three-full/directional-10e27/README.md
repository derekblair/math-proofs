# Exact directional Erdős #366 search with batched arithmetic

For the proposed pair (n,n+1), this searches positive n with n
2-full and m=n+1 3-full, inclusively bounding m. This is the
[direction on the problem page](https://www.erdosproblems.com/366).
A separate optional reverse control picks 3-full m=n and tests
m+1 for 2-fullness. Its positive controls are the known reverse
pairs (8,9), (12167,12168), not witnesses for the original direction.

The comparison is the [prior primary 10^25 sweep receipt](https://raw.githubusercontent.com/techno-optimist/erdos-frontier-atlas/165f845a061c73c104a639efa9dce0a531b7d602/certificates/erdos-366/RESULT.json)
(22,565.5 core-seconds for both orientations, 1,620,172,043
candidate triples including duplicates; the endpoint m=10^25+1
is separately known not to be 3-full). Its use of the square/cube
test for a stripped residual is credited. Product/remainder trees
and batch small-prime detection are classical (see [Bernstein,
How to find smooth parts of integers](https://cr.yp.to/factorization/smoothparts-20040510.pdf)).
The change here is the combination of canonical candidate
deduplication, compile-time small-prime wheel, and batched
primorial detection for this specific directional search. A
timing comparison with the prior sweep is not hardware-normalized
and compares one target orientation to the prior two.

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

## Replay

Linux LP64 with GCC, GNU OpenMP, GMP/GMPXX development libraries, and
Python 3 for independent control. No accesses to external data.

```sh
g++ -O3 -std=c++20 -Wall -Wextra -fopenmp directional.cpp -lgmpxx -lgmp -o sweep366
OMP_NUM_THREADS=4 ./sweep366 10000000 reverse
python control.py
OMP_NUM_THREADS=8 ./sweep366 1000000000000000000000000000
```

A preliminary independent sequential implementation of the same batched
classifier had no hits among 21,055,957 inputs at m≤10²⁰ in 8.798s.
The parallel code matches single-/multi-thread count at 10⁶ and finds
both known positive reverse controls at 10⁷.

The independent Python sieve scans the prime valuations of all integers
at the small control bound, not just generated 3-full inputs. For cases
that exercise the 97–B primorial and the residual logic, run:
```sh
g++ -O3 -std=c++20 -fopenmp control_classifier.cpp -lgmpxx -lgmp -o controls
./controls >/dev/null
```
This separately compares 13 inputs spanning the three prime ranges and
a 4,433-input repeated batch against independent trial-division 2-full
classification.

The endpoint m=10^27+1 is excluded separately by the prime 7:
m≡0 (mod 7) but m≡42 (mod 49). The accompanying
`endpoint_not_cubefull` theorem checks the required nondivisibility
by 7³ in Lean, so a successful sweep through m≤10^27 covers the
lower member 1≤n≤10^27.


## Completed 10^27 result

The exact forward sweep found **no positive n ≤ 10^27** such that
n is 2-full and n+1 is 3-full, including the separately Lean-checked
upper endpoint n=10^27. The unrestricted successor stream contained
4,626,664,451 values including 1; excluding 1 yielded 4,626,664,450
candidate positive n over 9,380,000 canonical kernels. An independent
streaming Python sum confirmed both canonical counts. The small-prime
wheel retained 1,345,050,485 inputs; B=251189. There were no hits.
Wall time was 11m36.796s; aggregate user CPU 80m41.606s across eight
requested threads, on this cloud machine.

Relative to the separately cited external 10^25 receipt, this has
a ceiling 100 times greater. It is not this repository's record: the
[earlier independent solver in PR #139](https://github.com/derekblair/math-proofs/pull/139)
already reported zero forward pairs in (10^26,10^27] and (10^27,10^28].
This implementation covers the contiguous lower interval from 1 and
independently overlaps the first of those bands: subtracting the
10^26 canonical count from the 10^27 count gives exactly 2,482,329,060
more successors, matching that first band. The unbounded problem is
open. The pure-cube 10^42 slice is a separate restriction and does
not raise the unrestricted directional bound.

Additional independent canonical count replay:
```sh
python canonical_count.py 1000000000000000000000000000
```
