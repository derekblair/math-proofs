# Erdős 366: exact fourth-power successor subsearch

This checks the original orientation: positive 2-full x^4-1 immediately followed by the 3-full integer x^4. This is only the perfect fourth-power subfamily, not the full directional problem and not a solution. Fourth powers can fall outside the previous perfect-cube subsearch.

For integer x≥2, factor x^4-1=(x−1)(x+1)(x²+1). Any pair of factors has gcd dividing 2, so all three odd cores must independently be 2-full. If x is even each term is odd. If x is odd the product already has valuation at least 3 at 2 (in fact at least 4) and the quadratic has valuation exactly 1; the test on (x²+1)/2 is exact for its odd core.

Enumerate all odd 2-full u≤L+1 uniquely as a²b³ with a,b odd and b squarefree (separate the odd part of each exponent). If x is even, test x=u+1 with u+2 in the same ordered set. If x is odd, exactly one of x−1 and x+1 has valuation 1 at 2; write this as 2u. Test the corresponding x=2u+1 or x=2u−1 and look up the odd core of u+1 or u−1, respectively. These classes are disjoint. The code excludes the x=1 degenerate endpoint. No positive x is skipped by the linear gate.

For the remaining odd quadratic, any odd prime divisor is 1 mod 4: x has order 4 in the prime residue field. Check valuations of such primes up to the least B with B^5≥L²+1, reject valuation one, and strip each accepted prime completely. The positive residual then has at most four prime factors counted with multiplicity. It is 2-full iff it is a perfect square or cube, by the allowed exponent multisets ∅, (2), (3), (4), (2,2). GMP uses exact integer tests, not factoring heuristics or probable primality. All arithmetic used in the generator and cutoff checks fits the explicit unsigned integer sizes at L≤10^14. The program does not form x^4.

## Replay

```sh
g++ -std=c++20 -O3 -Wall -Wextra quartic.cpp -lgmpxx -lgmp -o quartic
python3 control.py ./quartic
./quartic 100000000000000
lean Quartic.lean
```

The independent Python control uses exhaustive linear-part valuation screening and literal prime valuations in all three factors through x=100,000. It checks exact generator output, with 11 linear candidates and zero hits. The complete x≤10^14 run enumerates 8,010,922 odd powerful numbers, leaves exactly 7 even and 37 odd linear candidates, and finds zero hits. This excludes exact fourth-power successors up to 10^56 only. The Lean file checks the factorization and shared-divisor identities, the odd quadratic's residue modulo 4, and a residual exponent-count implication, not the executable or a kernel census.

Problem statement: [Erdős #366](https://www.erdosproblems.com/366). For the earlier general directional benchmark see its [primary 10^25 receipt](https://raw.githubusercontent.com/techno-optimist/erdos-frontier-atlas/165f845a061c73c104a639efa9dce0a531b7d602/certificates/erdos-366/RESULT.json). The much larger height here is strictly for fourth powers, not a new general lower bound or priority claim.
