# Exact finite search for consecutive 3-full integers through 10^24

For a positive integer n, 3-full means every prime divisor has exponent at least three. This independently exhausts all positive pairs with a lower endpoint at most 10^24 (including the potential crossing between 10^24 and 10^24+1). It does not exhaust the wider 2-full/3-full problem, identify a counterexample, or settle Erdős #366. No world-record or literature-priority claim is made.

## Canonical enumeration

Every 3-full number is uniquely a^3 b^4 c^5 with positive a,b,c, squarefree b and c, and gcd(b,c)=1. For a prime with positive valuation e≥3, choose coefficient exponent 0,4,5 when e is congruent to 0,1,2 modulo 3, respectively, then put the nonnegative remaining exponent divided by three in a. Conversely every represented number is 3-full. Thus b and c may share primes with a, but not with each other.

For endpoints L,H, enumerate squarefree c≤floor(H^(1/5)); for each enumerate squarefree b≤floor((H/c^5)^(1/4)), excluding gcd(b,c)>1. Let q=b^4c^5. The permitted a range is floor_cuberoot((L−1)//q)+1 through floor_cuberoot(H//q), inclusive. All root computations use Euclidean integer operations, not floating point. Count all generated values before filtering. Regenerating the canonical representation at n≤50,000 agrees exactly with a separate trial-factorization sieve and yields 97 numbers, including 1. This small check is a regression control, not a replacement for the proof of the normal form.

## Necessary wheel, exact sorting and pair coverage

Any even 3-full endpoint is 0 mod 8. Hence if an odd vertex is 1 mod 8 only its −1 neighbor could be 3-full, and if it is 7 mod 8 only its +1 neighbor could be; all other odd residues are unable to participate. An even vertex may use either sign. For each candidate sign separately and each small odd wheel prime p, if n±1 is divisible by p require divisibility by p^3. Keep a value if at least one sign has survived every necessary test. Both endpoints of any true pair pass, with opposite directions.

Packed records use unsigned uint64 high and low limbs. The Python-int path and the vectorized limbs path agree on boundary and crossover tests. The primitive multiplication partitions each 64-bit factor into 32-bit halves, accumulating the exact carry; for n≤10^24 the integer upper limb is smaller than 2^16 and a^2≤10^16. The p^3 wheel uses (high · 2^64 + low) mod p^3 (reduce the factors before the product). All NumPy vector operations are unsigned integer arithmetic. Sort the resulting value list lexicographically by high then low. A true pair cannot have any integer strictly between its endpoints, so if both survive the filter it must be a neighboring pair in sorted order. The comparison explicitly handles an increment crossing the uint64 limb boundary. No probabilistic test or incomplete factorization can silently reject an input.

## Exact results and all crossings

| Inclusive endpoints | Nonempty coefficient families | 3-full values | Wheel survivors | Adjacent hits | Sorted little-endian SHA-256 |
| --- | ---: | ---: | ---: | ---: | --- |
| 1, 10^22 | 518,001 | 98,566,055 | 47,730,042 | 0 | 6fac593f9542b0249f6da0209e38788030c5f7571da7741343ee29152e156635 |
| 10^22, 10^23 | 925,326 | 114,462,485 | 55,507,079 | 0 | 01d97c742620db43921a3363d39e38cc908e82e6fb080612306d4fdf744af5f0 |
| 10^23, 4·10^23 | 1,163,617 | 125,687,210 | 60,975,194 | 0 | 2095264213b0cb89fdba6b7c92572960eec32731edda8dba2becebba8be09e41 |
| 4·10^23, 10^24 | 1,262,537 | 121,444,336 | 58,931,144 | 0 | b2106911f8949b9a4ab98177bd6ff5e089ece6bf411079910074a7aecac16e8f |

Each interior boundary is itself a 3-full product of 2 and 5, hence counted in two chunks. Subtract three duplicate endpoints from the sum of raw counts to get **460,160,083 distinct 3-full values** through 10^24. Each pair of consecutive integers within the overall range occurs wholly within at least one overlapping chunk. An independent raw-only checker reverses the coefficient loop order, marks only prime squares, and verifies each integer cube root by its exact cubed inequalities; it reproduced all four raw and coefficient-family counts.

As a separate boundary control, here are small primes of exponent below three in the two neighbors B−1 and B+1 of each positive split point B. Their exact valuations are verified directly modulo p^(v+1).

| B | Witness for B−1 (p,v) | Witness for B+1 (p,v) |
| --- | --- | --- |
| 10^22 | (3,2) | (89,1) |
| 10^23 | (3,2) | (11,1) |
| 4·10^23 | (3,1) | (7,1) |
| 10^24 | (7,1) | (17,1) |

No positive pair can cross below the lower endpoint 1. The last row independently excludes the upper crossing, so the searched assertion can be stated with the lower endpoint at most 10^24. These crossing witnesses do not require factoring either entire neighbor.

Reproduce offline with Python 3.12 and NumPy on a 64-bit machine:

    python3 interval-search.py --full

The expected counts and sorted-stream digests are asserted for all four chunks, and each chunk prints its crossing checks and measured maximum resident memory on Linux. A single block can instead be replayed by passing its decimal inclusive endpoints. For the independently repeated 10^22-to-10^23 block, the exact digest/count/zero result is unchanged; measured peak resident memory was 1,794,764 KiB (about 1.71 GiB) and wall time 100.5 seconds on the test VM. The largest-retained block, 10^23 through 4·10^23, also reran with identical digest, zero pairs and both outer crossings: 1,963,528 KiB (about 1.87 GiB) peak, 110.3 seconds. Allow 3 GiB to run any listed block; the packed arrays and temporary concatenation occupy under 2 billion bytes in the largest listed block before allocator/work-buffer overhead. Never infer unchecked ranges from the observations.

## Literature comparison

Erdős states the consecutive 3-full question on printed page 31 in his [1976 paper](https://www.renyi.hu/~p_erdos/1976-39.pdf#page=7). [OEIS A060355](https://oeis.org/A060355) lists a contributor's table of consecutive *square-full* pairs below 10^22, which was used as the earlier comparison point in [the public Erdős problems notes](https://github.com/erichou1/erdos-open-problems/blob/main/verifiable/all_verifiable_problems.tex). The two cited special 2-full/3-full pairs are not pairs of two 3-full integers. Nearby [Narumi–Tachiya (Nov. 2026)](https://arxiv.org/abs/2611.20656) studies counts of k-full numbers between consecutive k-th powers, not a search for adjacent 3-full integers. A targeted source search did not establish a current world record, so this packet asserts only its exact independently reproduced interval and scope.
