# Sparse split-prime neighbors of perfect cubes: all heights

**Result.** Let x≥2 be an integer. A positive 2-full predecessor x³−1
of x³ must have at least two distinct prime divisors congruent to 1
modulo 3. If x³+1 is 2-full and has at most one such divisor, then
x is 2 or 23, giving exactly (8,9) and (12167,12168), the two known
pairs in the reverse orientation of the stated Erdős problem.

In either orientation, if the other member is 3-full, even the
third-cyclotomic factor with its factor of 3 removed must have at
least two distinct primes, each 1 modulo 3. In fact, that stripped
factor cannot be a perfect power with exponent ≥3. No height cutoff
is assumed. This does not resolve the stated #366 or its weaker
consecutive-3-full variant. The new application is derived from
classical external Diophantine theorems; we do not claim priority
for those theorems or the known reverse witnesses.

## Proof

Both relevant factorizations are LΦ with Φ=y²+y+1: in the predecessor
case y=x and L=y−1; in the successor case y=x−1 and L=y+2. In both
cases gcd(L,Φ) divides 3 by polynomial division. When y≡1 mod3,
v3(Φ)=1 by Φ(3t+1)=3+9(t²+t), and otherwise 3∤Φ. Put
Z=Φ/gcd(3,Φ). Every prime divisor p of Z is 1 mod3: y is a nontrivial
cube root of unity mod p, since y³−1=(y−1)Φ and p∤y−1. Moreover
Z is coprime to L. If y=1, this is the successor x=2, giving 8,9;
otherwise Z>1.

Assume first that LΦ is 2-full with at most one prime 1 mod3.
Then Z=p^e with e≥2. If 3∤Φ, the classical n=3 case of
Nagell–Ljunggren forces y=18 (the unique nontrivial positive
solution to y²+y+1=t^e, e≥2). But L is then 17 or 20, each
coprime to Φ=343 and not 2-full.

If 3|Φ, Nagell's theorem on y²+y+1=3t^e excludes all e≥3 for
y>1. Therefore Z=p². Set s=(2y+1)/3; then (2p)²−3s²=1.
Write C_i+W_i√3=(2+√3)^i. The standard positive Pell
parametrization gives C_i=2p, W_i=s. Multiplication by 2+√3
shows C_(i+1)≡W_i and W_(i+1)≡C_i mod 2, so as C_i is even
the index is odd, i=2j+1. Expanding the unit power gives
W_(2j+1)=C_j²+4C_jW_j+3W_j². Together with C_j²−3W_j²=1,
this yields
  y−1 = 3 C_(j+1) W_j,
  y+2 = 3 C_j W_(j+1).

An odd prime q dividing C_m for any m satisfies q≠3 by the Pell
equation and W_m is a unit modulo q. The identity
−3W_m²=1 mod q says −3 is a square, hence gives a root of
u²+u+1 via u=(−1+√−3)/2; this root is not 1 since q≠3.
Thus q≡1 mod3. The C factor in the applicable formula for L is
coprime to p, since L is coprime to Z. Any odd divisor of this C
would be a second prime 1 mod3 in LΦ; therefore C is a power of
two. If C is even, W is odd and C²=1+3W²≡4 mod8, forcing
v2(C)=1 and thus C=2. Otherwise C=1. As C_m increases strictly,
this means m≤1.

In the predecessor formula the index is j+1, and j≥1 since y>1
implies W_(2j+1)>W_1=1. That is impossible. In the successor
formula the index is j and only j=1 remains; W_3=15 gives y=22
and x=23. Its neighbor is 12168=2³·3²·13². The first case
x=2 gives 8,9 as above. Both pass the exact test and neither has
a 3-full neighbor.

Finally suppose LΦ is 3-full. Then Z is 3-full. If y>1 and Z
is any perfect power t^e with e≥3, the two classical
classifications above either exclude it (ramified) or force
y=18 and fail fullness on L (unramified). In particular Z cannot
be a prime power, and must have at least two split primes.
This argument applies to a cube on either side of a consecutive
3-full pair.

### Additional square-case restriction for consecutive 3-full numbers

If Z is square, then only the ramified branch is possible, and write
Z=t². The identical Pell argument uses C_i=2t; primality was not
used in the unit identity. Except x=2 or 23, the C factor of the
applicable L formula has index ≥2 and therefore has some odd
prime q≡1 mod3. This prime does not divide Z. As a full
3-full neighbor already forces two distinct primes in Z, any
such neighbor with square Z has at least *three* split primes
in the whole term. Thus, when there are exactly two split primes
in any 3-full neighbor of a cube, they are both in Z and their
exponents (both ≥3) are coprime: otherwise Z would be square or
a perfect power of exponent ≥3, both ruled out in this scope.

## Optional fourth-power comparison

If x⁴−1 is 2-full, it also has at least three distinct prime
divisors (no congruence class claimed). Factor it as
(x−1)(x+1)(x²+1). For even x, the factors are pairwise coprime.
If x≥4 all are >1, and if x=2 then x⁴−1=15 fails. For odd x≥3,
the odd parts of the three factors are pairwise coprime and both
2 and an odd prime from (x²+1)/2 divide x⁴−1. At most two total
primes would force x−1,x+1 both powers of 2. Positive even
powers of 2 at distance two must be 2 and 4, so x=3, but
3⁴−1=80 is not 2-full. The divisor-count argument handles
perfect higher powers whose exponent is divisible by 3 or 4
by writing them as a cube or fourth power.

## Provenance and verification

* [Primary catalogue statement and reverse examples](https://www.erdosproblems.com/366).
  The 10²² figure there is an OEIS/table comparison associated with the
  known reverse-direction examples, not a record we claim to establish.
* [ProjectForty2 source atlas](https://github.com/techno-optimist/erdos-frontier-atlas/blob/main/book/BOOK.md)
  explicitly reports its original-direction 10²⁵ exclusion. Our earlier
  #167 research computed the original-direction 10²⁷ bound; this proof
  does not run or extend that global finite scan.
* [Bugeaud–Mihăilescu, Math. Scand. 101 (2007), Introduction](https://journals.msp.org/mscand/article/view/659)
  cites the settled 3|n case of Nagell–Ljunggren; see the author's
  [paper PDF](https://irma.math.unistra.fr/~bugeaud/travaux/PredaYann1.pdf).
* [Bennett–Patel–Siksek, Mathematika, §3](https://personal.math.ubc.ca/~bennett/BePaSi-Mathematika-2017.pdf)
  explicitly credits Nagell's positive-integer classification for
  y²+y+1=3t^e, e>2. The original is Nagell, Norsk Mat. Forenings
  Skr. I (2), 1921, 1–14.
* The Lean file checks local Pell arithmetic with monomial placeholders,
  residue restrictions modulo 3 and 8, and the literal numeric endpoints.
  Nagell–Ljunggren/Nagell, Pell parametrization and the
  full support classification are not formalized in this file.
