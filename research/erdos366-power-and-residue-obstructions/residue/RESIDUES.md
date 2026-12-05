# Two infinite ramified progressions excluded, at all heights

Consider a 3-full neighbor of a positive perfect cube, in either
orientation. Write the neighbor as LΦ, with Φ=y²+y+1 and L=y−1
for a predecessor (cube base y), or L=y+2 for a successor
(cube base y+1). Suppose that the neighbor has exactly two distinct
prime divisors ≡1 (mod 3), given by p,q, and that 3|Φ. Then
Φ=3p^a q^b with a,b≥3 and gcd(a,b)=1, by the exact sparse
split-prime theorem: no exponent ≥3 perfect power by Nagell, and
a square would supply a third split prime from the linear Pell
factor. In this two-split-prime ramified branch, **neither** of
the following congruence pairs is possible (p,q may be exchanged):

* p≡43 and q≡67 (mod 1287=9·11·13);
* p≡13 and q≡73 (mod 3843=9·7·61).

These are unrestricted-height exclusions for infinite congruence
classes of primes, not claims that all p,q are excluded.

## Proof

Because v3(Φ)=1 and LΦ is 3-full, 9|L. Write y=1+3t;
then in the predecessor t≡0 (mod 3), and in the successor
t≡−1 (mod 3). In either case Φ/3=1+3t(t+1)≡1 (mod 9).
Thus p^a q^b≡1 (mod 9).

In the first family, the mod 9 powers of p,q give a≡b (mod 3)
since p≡7≡4^2, q≡4. Modulo 11, p≡−1 and q≡1,
while Φ cannot be −3 (mod 11), as it is not in the
quadratic image. So a is even. The modulo-13 bases are
4,2, each of order dividing 12. Impose a even and a≡b
(mod 3). The only (a,b) mod 12 for which 3·4^a·2^b
is in the image of y²+y+1 mod 13 are
(0,0),(2,8),(4,4),(6,0),(8,8),(10,4).
Thus b is even too, contradicting gcd(a,b)=1.

In the second family, p≡4,q≡1 (mod 9), forcing
a≡0 (mod 3). The modulo-7 bases are 6,3, whose orders
divide 6. The residual possibilities for b mod 3, with
a≡0 mod 3, are {0,2}. The modulo-61 bases are 13,12
whose orders divide 15. The residual possibilities for
b mod 3, with a≡0 mod 3, are {0,1}. Therefore b≡0
(mod 3), again contradicting gcd(a,b)=1.

All image tables use literal residue images, not Euler
pseudoprimality tests or numerical estimates. They are
enumerated independently by Python and kernel arithmetic
controls. The reductions of exponents modulo the respective
periods and the Pell/Nagell gcd premise are prose.

## Context

Source for the classical coefficient-3 Nagell theorem:
[Bennett–Patel–Siksek, Mathematika, §3](https://personal.math.ubc.ca/~bennett/BePaSi-Mathematika-2017.pdf).
The preceding all-height sparse split-prime proof gives the
gcd premise via Pell; this note does not claim novelty for the
classical paper or that either form of Erdős #366 is settled.
