# Original Erdős #366 direction with a perfect-cube successor

This is a restricted independent search for a 2-full integer one
below an exact positive cube. It does not cover all 3-full
successors above the general census. The cubic value itself is
never formed in C++, allowing bounds much larger than 128 bits.

For x≥2,
```
n=x³−1=(x−1)(x²+x+1),
gcd(x−1,x²+x+1)=gcd(x−1,3).
```
The gcd identity follows by reducing x²+x+1 modulo x−1. For
every p≠3, the two factors have disjoint support. Thus the 3-free
part of x−1 must be 2-full. Conversely, the part from the first
factor is sufficient away from 3, and similarly the remaining
quadratic must be 2-full away from 3.

If x≡1 mod 3, writing x=3t+1 yields x²+x+1=3(1+3t+3t²),
so the exponent of 3 in the quadratic is exactly one. Its
valuation in the product is therefore ≥2 regardless of the
exact positive exponent of 3 in x−1. If x≢1 mod 3 neither
factor is divisible by 3. This establishes the exact test:
write x−1=3ʳu with gcd(u,3)=1; then n is 2-full iff u and
(x²+x+1)/3^[r>0] are both 2-full.

Enumerate 2-full u uniquely as b³y² with b squarefree, neither
b nor y divisible by 3; this uses prime valuations modulo 2.
For x≤L, use 3ʳb³y²≤L−1 and exact integer arithmetic. This
is far smaller than enumerating all L−1 multipliers. Test
the remaining quadratic by the exact batch classifier in the
directional census README. A printed hit reports the actual
cube multiplier (not the residual as a purported consecutive pair).
At L=10^14, each evaluated quadratic is ≤L²+L+1<2^128;
the equivalent successor ceiling is 10^42.

```sh
g++ -O3 -std=c++20 -Wall -Wextra -fopenmp cube_directional.cpp -lgmpxx -lgmp -o cube366
OMP_NUM_THREADS=1 ./cube366 100000
python cube_filter.py 100000000000000 --count
OMP_NUM_THREADS=4 ./cube366 100000000000000
```

The Python control compares the generated necessary candidate
list against independent trial division through x=100,000; it
counts 28,659,687 candidates at L=10^14 by summing y-range sizes.
The Lean 4.27 file CubeFilter.lean kernel-checks the factorization
identity, the shared-divisor restriction, and the 3-adic
quadratic computation, not the search itself.

## Result

At x≤10^14, the complete run screened 28,659,687 quadratic
candidates (independent Python count agrees). 13,137,855 passed
the small-prime wheel; the exact residual cutoff was B=398108.
There were no hits. Wall time 42.256s, aggregate CPU 56.030s.
At x≤100,000 the generator screened 821 candidates, checked
against its independent trial-division control. The [primary baseline 10^25 search](https://raw.githubusercontent.com/techno-optimist/erdos-frontier-atlas/165f845a061c73c104a639efa9dce0a531b7d602/certificates/erdos-366/RESULT.json) was unrestricted in successor exponent; this more
distant result is *only* for perfect-cube successors.

The general classifier soundness proof is included in
DIRECTIONAL-CLASSIFIER.md (its general search parameters are
not needed to replay this restricted search). The small archive
contains source, logs, and supporting Lean lemmas, not an end-to-end
kernel certificate or any result of the ongoing 10^27 run.
