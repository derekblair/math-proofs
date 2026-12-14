# Local census and a nonlocal Pell-square subproblem of Erdős #366

The target orientation is n 2-full and n+1 3-full, with n>0.
Write n=B u² with B=d³, n+1=A v³ with A=b⁴c⁵, where b,c,d are
squarefree and pairwise coprime. Coprimality of A,B is forced by
difference one. None of the results below solves the overall problem.

## Exact local-solubility criterion

For fixed coprime canonical A,B, the equation A v³−B u²=1 has
solutions modulo every positive modulus if and only if:

* when 2|A, B≡7 (mod 8);
* when 3|A, B≡2 (mod 3);
* when 3|B, A≡±1 (mod 9);
* for every p≥5 dividing A, −B is a square in F_p;
* for every p≥5 dividing B, A is a cube in F_p.

These conditions involve only coefficient primes and 2,3. The CRT
reduces the problem to prime powers. At p≥5 and p|A, p∤B, reducing
the equality mod p gives B u²=−1, solvable exactly when −B is a
square, as one sees by using B u mod p. Sufficiency follows by setting
v=0 and Hensel-lifting the unit square root. At p≥5 and p|B set
u=0 and Hensel-lift the unit cube root of A^−1, equivalent to A
a cube. When p∤6AB use X=ABv, Y=AB²u, giving the nonsingular
projective Mordell model Y²=X³−A²B³ over F_p. The Hasse lower
bound p+1−2√p>1 for p≥5 gives an affine point, since there is
only one point at infinity. Its original affine point is smooth:
both partial derivatives could vanish only at (u,v)=(0,0),
which is not a solution. Thus it lifts to every prime power.

At p=2, if A is odd, take u=0 and cube-root A^−1 modulo any
2-power: the unit derivative 3v² gives a simple lift from v=1.
If A is even, 16|A, so reducing mod 8 forces u odd and
−B≡1 mod 8. This is sufficient by setting v=0 and square-rooting
−B^−1. Any odd unit ≡1 mod 8 has a root mod 8. If x works mod
2^k, k≥3, the squares of x and x+2^(k−1) differ by 2^k modulo
2^(k+1), so at least one works at the next level.

At p=3, when 3|A, require B≡2 mod3 and then set v=0, lifting
the unit square root by derivative. When 3|B, 27|B, hence
A v³≡1 mod9 forces A≡±1. Conversely choose u=0 and find a cube
root of A^−1 at each 3-power: ±1 are unit cubes mod9, and from
level k≥2 the perturbation x+3^(k−1)t changes the cube by
3^k x²t modulo 3^(k+1), attaining all lifts. If 3∤AB, choose
u=1 mod3 and v with Av=1+B mod3. Keep any integer representative
of v fixed and Hensel-lift u using the nonzero u derivative.
This includes v=0 mod3. The two finite root recurrences establish
solubility modulo all powers (and Z_p-solubility also follows by
compactness if desired).

Finally, any modular representatives can be made positive by adding
the modulus. Thus a passing coefficient pair cannot be ruled out
by finitely many congruences alone. Passing says nothing about an
integer witness.

References: the [IMD work archive](https://explorer.imd.fun/jobs/989aa56e-81a1-4585-9d8a-5a22a6ab4c8f)
already lists the normal-form/Mordell reduction and a necessary
negative-coefficient square test. This criterion is the direct
specialization of standard local-elliptic theory. For the classical
ingredients see [Hasse's bound, Sutherland lecture 7](https://math.mit.edu/classes/18.783/2021/LectureNotes7.pdf)
and [Hensel, Sutherland lecture 8](https://ocw.mit.edu/courses/18-782-introduction-to-arithmetic-geometry-fall-2013/pages/lecture-notes/).
No priority claim is made.

Exact Python controls: 8,368 direct higher-prime-power comparisons.
With A≤10^9 and d≤2000 there are 211,189 coprime coefficient pairs;
181,052 have a structural local obstruction at all heights and
30,137 are everywhere locally soluble. These are numbers of
coefficient pairs, not numbers of n. Structural.lean kernel-checks
the necessary rules at 2,3, elementary perturbation identities,
and Pell algebra, not Hasse/Hensel or the census in full.

## Nonlocal computation: pure cubes and a square stripped cyclotomic factor

Let v=x≥2, A=1, so x³−1=d³u². Restrict now to
x²+x+1=3z². Write C_k+W_k√3=(2+√3)^k. Since 2x+1 is
divisible by 3, set 2x+1=3w. Completing the square gives
(2z)²−3w²=1. By standard Pell theory C_t=2z, W_t=w with
t odd (the recurrence C_(t+2)=4C_(t+1)−C_t, C_0=1,C_1=2,
shows parity alternation). Write t=2k−1, k≥1. Expanding the
powers of the Pell unit, or subtracting their symmetric sums,
gives W_(2k−1)=1+2 C_k W_(k−1), hence x−1=3 C_k W_(k−1).

We have gcd(C_k,W_(k−1))=gcd(2,W_(k−1)), because
C_k=2 C_(k−1)+3 W_(k−1) and Pell forces the previous C,W
coprime. In addition 3∤C_k, and every odd prime p|C_k
has p≡1 mod3: its Pell equation implies (1/W_k)²=−3 mod p,
providing a nontrivial cube root of unity by the quadratic
formula. In the equation x³−1=3z²(x−1)=d³u², an odd prior
prime valuation in C_k is therefore possible only at primes
p|d with p≡1 mod3. Thus the squarefree part e of C_k divides
2 times the product of all such p. This is why only finitely
many e need be checked for fixed d, at all heights.

Cohn's theorem [as quoted in Bennett–Walsh Thm.1.1](https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf)
rules out e=1: for d_Pell=3 the only possible square values would
be 2 and 7, neither square. For e>1 squarefree, Bennett–Walsh
Thm.1.2 forces k to be the least positive index α(e) with e|C_k.
If no such index exists, or C_k/e is not square, this e is
discarded. Otherwise reconstruct x=(3 W_(2k−1)−1)/2 and check
exactly whether x≥2 and (x³−1)/d³ is a positive integer square.
This is a terminating all-height test for the restricted branch,
not for unrestricted x³ successors when d has an allowed prime.

For a squarefree coefficient, α(e) can be computed without
cycling through e² residue states. At odd p≠3, work in the
norm-one subgroup of F_p[t]/(t²−3). In the split case the
group is isomorphic to F_p^×; in the nonsplit case it is the
kernel of the finite-field norm from F_(p²)^×. Thus the cyclic
group has order p−(3/p). Write ε=2+t. Since
2C_k=ε^k+ε^(−k), C_k≡0 iff ε^(2k)=−1. If the order O of ε
is not divisible by 4 this is impossible; otherwise it says
k=α(p) times an odd integer, with α(p)=O/4. At p=2 apply
the parity recurrence, giving α(2)=1 with the same odd-multiple
criterion. At p=3 there is no such k. Combinations exist iff
all component α(p) have equal 2-adic valuation; then α(e) is
their least common multiple. The code computes O by removing
prime factors from p−(3/p) with modular exponent tests.

Replay: `python check.py; python pell.py`. The rank method
matches direct finite-orbit computation for every squarefree
e<1000. Conditioning on the square cyclotomic factor, all
6,083 squarefree d≤10,000 are excluded at all heights by checking
1,875 distinct relevant e>1. The archived log reports 2,322 entries
in the rank cache. The preceding control populated it with the 607
squarefree inputs from 2 to 999, of which 447 lie outside the search.
The independent replay counts the two sets separately. See the
[verification report](../../../VERIFY-167.md).

## Correctly credited infinite subfamily

If d has no prime p≡1 mod3, the cyclotomic factor is a square
unless x≡1 mod3: any p≠3 dividing x²+x+1 has order 3 for x
mod p, hence p≡1 mod3; and x−1 shares no such prime. But
x²+x+1 is strictly between x² and (x+1)². Thus the square
stripped cyclotomic hypothesis above is automatic in this
case. Only e=1,2 are possible; e=2 yields k=1,x=1 and no
positive n. This is **already Cohn (1991)**, stated explicitly
as Theorem 4.1 in [Walsh 2004, Bennett's abc theorem](https://publi.math.unideb.hu/paper/991/download/10_5486_PMD_2004_3204.pdf),
by writing x³−d(du)²=1. Chan's [2025 paper on cube-centered
triples](https://math.colgate.edu/~integers/z7/z7.pdf) also
uses the same initial cyclotomic/Pell reduction in a different
triple problem. The independently reproduced argument is not
a rediscovery claim. The concrete computational addition is
the fixed-d rank test and its scoped replay; no priority beyond
that documented comparison is asserted.
