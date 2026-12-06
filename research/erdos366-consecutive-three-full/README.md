# Erdős 366, both sides 3-full: exact bounded searches

[Original Erdős (1976), p. 31](https://users.renyi.hu/~p_erdos/1976-39.pdf)
asks whether any two consecutive 3-full integers exist.
[Current problem page](https://www.erdosproblems.com/366) and
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/366.lean)
list this as the weaker open question. The stronger directional
question asks whether a 2-full integer can be followed by a 3-full one.
These are only bounded exclusions, not solutions to either question.

Comparison: [OEIS A060355](https://oeis.org/A060355) gives an older
all-powerful-pair census below 10^22. A later independent stronger
directional search is reported through 10^25 by
[ProjectForty2](https://projectforty2.ai/). The logs through 10^23 and
10^25 here do not beat that bound. A separate batch using bounded
canonical kernels covers an incomparable coefficient-restricted range.

## Canonical generation

Each positive 3-full integer has the unique representation x^3 b^4 c^5,
where b,c are positive squarefree and coprime. For a positive prime
valuation e≥3, assign it as a multiple of 3 plus 0, 4 or 5 according
to e modulo 3; the latter two cases have e≥4 and e≥5, respectively.
Conversely, each such product is 3-full regardless of x,b and x,c
sharing prime factors. Write A=b^4 c^5 for the canonical kernel.

## Unconditional height census

```sh
g++ -O3 -Wall -Wextra -std=c++20 global.cpp -o global366
./global366 100000000000000000000000
```

Every kernel A≤X gives a sorted sequence A·x^3, x=1,2,… until its
values exceed X. Enumerate squarefree b,c with exactly bounded
powers, and use their coprimality to ensure the canonical form.
A monotone integer radix heap holds the smallest unread value
from each active sequence. The heap buckets partition by the
highest differing bit from the smallest key most recently
popped. The smallest nonempty positive-index bucket contains
the smallest queued key; after setting that key as the origin,
all entries in that bucket move to strictly lower-index buckets.
Bucket zero contains keys equal to the new origin. Replace the
popped head by its next term if in range. Thus the full stream
is emitted in strict order and differs by one exactly when an
adjacent emitted pair does. Bounds are inclusive on the larger
member. The implementation accepts at most 30 digits, so all
products used in the tested numeric domain fit unsigned 128 bits:
even the one-past final term of a nonempty stream is at most 8X.
Before a large run, the entire generated stream up to 10^6 is
compared against independent trial division.

## Canonical-kernel-limited high-height census

```sh
python check.py 10000000000000 "$(python -c 'print(10**150)')"
```

The signed difference equation is |A·x^3−B·y^3|=1, so gcd(A,B)=
gcd(x,y)=1. If A=B, they would both equal 1, and positive cubes
cannot differ by one. Relabel the coefficients so A>B. Then
α=(A/B)^(1/3)>1 is irrational, since coprime distinct canonical
kernels cannot both be cubes. For x≥2 the difference of cubes
identity yields
```
|α−y/x| = 1/[B·x^3·(α²+α(y/x)+(y/x)²)] < 1/(2·x²),
```
so Legendre's theorem implies that reduced y/x is a convergent
of α. Test x=1 separately. Modular prefilters are only necessary
conditions tested by exact cube-residue sets (both orientations).
To get α's convergents without floating point, put
u=floor((A·S³/B)^(1/3)), S a power of two, using integer cube
roots. The rational endpoints u/S,(u+1)/S enclose α. Their common
continued-fraction prefix is certified by the equal floor at each
step, since reciprocation on the relevant floor interval is
monotone decreasing. If the prefix ends too early, double S's bit
length and restart; irrationality guarantees eventual success for
any fixed finite prefix. Stop after the first common convergent
exceeds the denominator cutoff and check exact residuals of all
prior convergents. Controls independently compare all solutions
through x=32 for every coprime A>B in 1..89.

Kernel-limited result: 2,692 kernels through 10^13, 2,122,124
coprime coefficient pairs, 527,326 survived the stated moduli,
none gave a consecutive pair whose larger member is ≤10^150.
The 1,594,798 modulus-rejected pairs are impossible at **any**
height. This number counts pairs of coefficients, not integers.

`Approximation.lean` kernel-checks the integer cube-root enclosure
and a local valuation split and difference-of-cubes identity with Lean 4.27. It does not
verify either whole census or claim an end-to-end Lean result.

## Completed global runs

| Larger-member ceiling | Canonical sequences | Distinct 3-full integers | Adjacent pairs of gap one |
|---:|---:|---:|---:|
| 10^23 | 925,326 | 213,028,539 | 0 |
| 10^25 | 2,948,473 | 993,533,517 | 0 |
| 10^26 | 5,259,863 | 2,144,335,391 | 0 |

An independent Python total in independent_count.py, summing exact floor cube roots
floor((X/A)^(1/3)) once per canonical kernel, matches both counts
at 10^26. That independent total checks no number-count loss, not
the ordered gaps themselves. The 10^26 run extends the largest
prior numerical ceiling found in the literature check for the
weaker both-3-full question, but it does not extend the stronger
directional census. The prior exact primary receipt is [ProjectForty2
RESULT.json](https://raw.githubusercontent.com/techno-optimist/erdos-frontier-atlas/165f845a061c73c104a639efa9dce0a531b7d602/certificates/erdos-366/RESULT.json).
Its 1,620,172,043 candidates coincide with the count of *unrestricted*
triples x,b,c of x³b⁴c⁵ ≤10^25, which can repeat values. Our sequence
uses only canonical b,c and counts distinct integers.

Quick replay: bash replay.sh. Full-size replay: FULL=1 bash replay.sh.
Set LEAN to a Lean 4.27.0 executable and provide its matching Mathlib if needed.
