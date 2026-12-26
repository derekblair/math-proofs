# Exact finite search for consecutive 3-full integers in [10^22, 10^23]

For a positive integer n, 3-full means every prime divisor has exponent at least three. This independently exhausts the interval [10000000000000000000000, 100000000000000000000000] for pairs with two 3-full endpoints. It does not exhaust the wider 2-full/3-full problem, identify a counterexample, or settle Erdős #366. No world-record or literature-priority claim is made.

## Canonical enumeration

Every 3-full number is uniquely a^3 b^4 c^5 with positive a,b,c, squarefree b and c, and gcd(b,c)=1. For a prime with positive valuation e≥3, choose coefficient exponent 0,4,5 when e is congruent to 0,1,2 modulo 3, respectively, then put the nonnegative remaining exponent divided by three in a. Conversely every represented number is 3-full. Thus b and c may share primes with a, but not with each other.

For endpoints L,H, enumerate squarefree c≤floor(H^(1/5)); for each enumerate squarefree b≤floor((H/c^5)^(1/4)), excluding gcd(b,c)>1. Let q=b^4c^5. The permitted a range is floor_cuberoot((L−1)//q)+1 through floor_cuberoot(H//q), inclusive. All root computations use Euclidean integer operations, not floating point. Count all generated values before filtering. Regenerating the canonical representation at n≤50,000 agrees exactly with a separate trial-factorization sieve and yields 97 numbers, including 1. This small check is a regression control, not a replacement for the proof of the normal form.

## Necessary wheel, exact sorting and pair coverage

Any even 3-full endpoint is 0 mod 8. Hence if an odd vertex is 1 mod 8 only its −1 neighbor could be 3-full, and if it is 7 mod 8 only its +1 neighbor could be; all other odd residues are unable to participate. An even vertex may use either sign. For each candidate sign separately and each small odd wheel prime p, if n±1 is divisible by p require divisibility by p^3. Keep a value if at least one sign has survived every necessary test. Both endpoints of any true pair pass, with opposite directions.

Packed records use unsigned uint64 high and low limbs. The Python-int path and the vectorized limbs path agree on boundary and crossover tests. The primitive multiplication partitions each 64-bit factor into 32-bit halves, accumulating the exact carry; for n≤10^24 the integer upper limb is smaller than 2^16 and a^2≤10^16. The p^3 wheel uses (high · 2^64 + low) mod p^3 (reduce the factors before the product). All NumPy vector operations are unsigned integer arithmetic. Sort the resulting value list lexicographically by high then low. A true pair cannot have any integer strictly between its endpoints, so if both survive the filter it must be a neighboring pair in sorted order. The comparison explicitly handles an increment crossing the uint64 limb boundary. No probabilistic test or incomplete factorization can silently reject an input.

## Exact result and outer crossings

For the stated closed interval, 925,326 coefficient families are nonempty, with 114,462,485 3-full values. 55,507,079 pass the wheel. The sorted packed little-endian binary stream has SHA-256 01d97c742620db43921a3363d39e38cc908e82e6fb080612306d4fdf744af5f0. There were zero adjacent hits. Original exact run completed in about 105 seconds.

The pair (10^22−1,10^22) does not qualify since v3(10^22−1)=2: the residue modulo 27 is 9. The pair (10^23,10^23+1) does not qualify since v11(10^23+1)=1: the residue modulo 121 is 11. These are independently evaluated prime-valuation certificates, so the statement can equivalently exclude every pair having *at least one endpoint* in the verified closed interval. Any additional range must state its crossing treatment explicitly.

Reproduce offline with Python 3.12 and NumPy on a 64-bit machine:

    python3 interval-search.py 10000000000000000000000 100000000000000000000000

The expected count and digest are asserted for that interval. The record array is 888,113,264 bytes, and concatenation temporarily holds the filtered chunk records as well, for 1,776,226,528 bytes before allocator overhead and work buffers. Allow 3 GiB initial memory budget for a single run; the executable reports its measured maximum resident memory on Linux. For larger work use interval chunks and overlap one endpoint between adjoining intervals; every pair crossing a split is then included in one interval.

## Literature comparison

Erdős states the consecutive 3-full question on printed page 31 in his [1976 paper](https://www.renyi.hu/~p_erdos/1976-39.pdf#page=7). [OEIS A060355](https://oeis.org/A060355) lists a contributor's table of consecutive *square-full* pairs below 10^22, which was used as the earlier comparison point in [the public Erdős problems notes](https://github.com/erichou1/erdos-open-problems/blob/main/verifiable/all_verifiable_problems.tex). The two cited special 2-full/3-full pairs are not pairs of two 3-full integers. Nearby [Narumi–Tachiya (Nov. 2026)](https://arxiv.org/abs/2611.20656) studies counts of k-full numbers between consecutive k-th powers, not a search for adjacent 3-full integers. A targeted source search did not establish a current world record, so this packet asserts only its exact independently reproduced interval and scope.

A fresh independent root run reproduced the exact expected digest, all counts, and both boundary certificates. It reported 102.05 seconds and peak RSS 1,793,720 KiB. Timing is an environmental observation, not part of the certificate. For the exact code check, compare the counts, digest, crossing valuations, and zero matches rather than the timing fields.
