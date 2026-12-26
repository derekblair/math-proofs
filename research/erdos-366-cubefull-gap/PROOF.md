# Exact cubefull-neighbor search through 10^27

**Result.** There are no consecutive positive integers both at most 10^27 that are both 3-full (each prime divisor has valuation at least 3). This is a finite result for the two-cubefull variant of [Erdős problem 366](https://www.erdosproblems.com/366). It is not a solution to that variant, nor to the weaker condition on the first integer in the main question (squarefull, followed by cubefull). [ProjectForty2's search for the broader mixed variant](https://github.com/techno-optimist/erdos-frontier-atlas/tree/main/certificates/erdos-366) reports a previous exact bound of 10^25 for the main question. We do not claim a comparative speed record or a new bound for that stronger search problem.

## Exact predicate

Every cubefull integer has a unique representation as a³b⁴d⁵, where b and d are squarefree and coprime. For each prime, choose its role in b or d from its exponent modulo 3: multiples of three need neither; residue one requires exponent at least four; residue two requires exponent at least five. The excess after subtracting 4 or 5, when applicable, belongs in a³. Conversely these conditions directly imply cubefullness. Squarefreeness and gcd are checked exactly.

Any consecutive pair has an even endpoint. If even and 3-full it is divisible by eight, so its odd neighbor is ±1 modulo eight. For odd coefficient c=b⁴d⁵ the odd endpoint c a³ has c a³ ≡ c a (mod 8), since odd cubes have the same residue as their base. This identifies only two possible values of a modulo eight. The range scan generates precisely the odd endpoints satisfying that necessary condition, putting the adjacent even value into a candidate array if it lies in range and meets the necessary valuation tests at 15 small odd primes. Filtering forbids only valuations one and two. Each even endpoint is then generated exactly by the same cubefull representation with parity enforced. A Bloom filter has only false positives; every positive is resolved by exact equality on the sorted full-width even endpoint keys. There is no hashing in the equality decision, no probabilistic assumption, and no primality assumption on a cofactor.

Floating-point roots are only initial estimates and are corrected in both directions by exact 128-bit integer exponentiation. All input/output bounds and counts below fit the stated integer representation.

## Replay and controls

```sh
c++ -O3 -std=c++17 scan.cc -o scan
python3 controls.py
c++ -O3 -std=c++17 count_crosscheck.cc -o count_crosscheck
./count_crosscheck
./scan 1 100000000000000000000000000
```

The initial run through 10^26 used 5,259,863 coefficient pairs. It inspected 314,133,319 eligible odd endpoints, stored 99,973,941 distinct even candidate keys, and checked 1,516,537,298 actual even cubefull endpoints. There were 418,356,107 Bloom positives and zero exact intersections. Runtime was 356.5 seconds on the research VM, with other workloads running. The separate root-sum check, using alternative squarefree marking without scanning endpoints, reproduced the exact 2,144,335,391 total cubefull count, its even count, and the odd pre-filter count. The total agrees with [OEIS A362973](https://oeis.org/A362973). Five direct factor-sieve test windows up to one million checked the exact counters and output against a separate brute-force list. This finite verification is not Lean.

## Extension through 10^27

The same exact search on the closed interval [10^26,10^27] also found zero pairs. The two intervals share the integer 10^26, so no adjacent pair can cross their boundary without lying in at least one interval. This extends the stated bound for the two-cubefull variant to 10^27, not for the mixed squarefull/cubefull question.

```sh
c++ -O3 -std=c++17 -DBLOOM_BITS=31 scan.cc -o scan
./scan 100000000000000000000000000 1000000000000000000000000000
./count_crosscheck 100000000000000000000000000 1000000000000000000000000000
```

The wider table is merely a Bloom parameter; the final equality check is unchanged. The new interval scan used 9,380,000 coefficient pairs, inspected 363,283,331 eligible odd endpoints, and stored 115,762,887 distinct even keys. It checked 1,756,127,427 actual even endpoints and found 18,352,641 Bloom positives, of which zero were exact matches. Runtime was 572.2 seconds on the shared research VM. The independent root-sum calculation gives 2,482,329,061 cubefull numbers in this interval and reproduces both parity-filter counts. This total agrees with the difference between the cumulative OEIS counts, plus the common endpoint 10^26.
