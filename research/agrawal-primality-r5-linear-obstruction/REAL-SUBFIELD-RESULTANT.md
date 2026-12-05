# Effective affine-family finiteness for every prime cyclic degree r >= 5

Written proof with an exact replay. Not Lean-checked. This is a theorem
about candidate constructions, not a resolution of Agrawal's primality
conjecture. It supersedes the earlier r = 1 mod 4 restriction.

## Statement

Fix a prime r>=5 and at least two distinct affine functions with
positive integer slopes and integer intercepts. At an integer
parameter t, suppose the values are distinct odd primes, none
dividing r, and let N be their product. The following sets of t
are finite and effectively bounded:

1. the parameters for which all prime values are primitive modulo r
   and (X-1)^N=X^N-1 holds modulo (N,X^r-1);
2. if there are just two forms, the parameters for which at least
   one prime value is primitive modulo r and the congruence holds.

No condition on N^2 modulo r is needed for these restrictions.

## Local order constraints

Take a primitive factor q and write m=N/q, d=(r-1)/2.
Over F_q, inversion of the Frobenius map in the cyclotomic quotient
gives u^m=x^m-1, with x the class of X and u=x-1. Pick e in
{0,...,r-2} with m=q^e modulo r. Since x^r=1, we have
u^m=u^(q^e). Thus ord(u) divides m-q^e. The quotient is a field
of degree r-1 since q is primitive.

The full norm of u is r modulo q. Therefore ord_Fq(r)
divides both q-1 and m-1. This gives an obstruction if the cofactor
is not 1 at the rational parameter where the affine q takes value 1:
clear denominators to give a fixed nonzero integer D_1, as in
PRIMITIVE-AFFINE-FINITENESS.md. Then ord_Fq(r) divides |D_1| and q
divides r^|D_1|-1.

The second obstruction uses the maximal real subfield, not just a
quadratic field. Let zeta be a complex primitive rth root of unity.
Put gamma=2-zeta-zeta^-1 in the real subfield of degree d, and
gamma'=2-zeta^s-zeta^-s for s=q mod r. Both are positive real
algebraic integers. They are distinct: equality would make zeta^s
a root of the same monic quadratic as zeta and zeta^-1, forcing
s=±1, impossible for a primitive residue when r>=5.

In the cyclotomic quotient at q, let g,g' be their reductions.
Since q^d=-1 modulo r, g=(x-1)*(x^-1-1)=u^(1+q^d) is in
F_(q^d), is nonzero, and satisfies g'=g^q. The ratio b=g'/g is
a power of u. Its order divides

    S_d(q) = 1+q+...+q^(d-1),

because b=g^(q-1) and g^(q^d-1)=1. It also divides m-q^e.

## The shared crossing and the resultant

If all affine factors take the value 1 at the same rational
parameter, choose the primitive factor q with slope a. In the
variable z which equals that affine q, every other factor is
1+lambda_j*(z-1), where lambda_j=a_j/a>0. Therefore

    F_e(z) = product_(j != i) [a+a_j*(z-1)] - a^(k-1)*z^e

is an integer-coefficient polynomial with F_e(q)=a^(k-1)*(m-q^e).
The order of b is a common divisor of S_d(q) and F_e(q).

Each root omega of S_d is a nontrivial dth root of unity. For such
a point,

    |1+lambda*(omega-1)|^2
      = 1+2*lambda*(lambda-1)*(1-Re(omega)).

For an all-primitive family, choose a smallest slope: every lambda
is at least one and some are strictly larger because the forms
are distinct. Thus the modulus of their product at every omega
is strictly greater than one, unlike |omega^e|. For a two-factor
family where the designated primitive form need not be the smaller
slope, the single ratio lambda is positive and not equal to 1.
The same formula then gives a modulus different from one, in
either direction. In both cases F_e and S_d have no common root.
This works for composite d as well as prime d.

The integer resultant R_e=Res(S_d,F_e) is therefore nonzero.
The integral Bézout identity for the resultant implies that every
common divisor of S_d(q) and F_e(q) divides R_e. Equivalently, use the
determinant of multiplication by F_e in Z[z]/S_d and apply its
adjugate to 1 to obtain the identity. We deduce b^|R_e|=1, hence
g'^|R_e|=g^|R_e|. The prime q therefore divides the integer norm
from the real subfield of gamma'^|R_e|-gamma^|R_e|. The norm is
nonzero by positivity and inequality of gamma and gamma'. It depends
on the fixed forms, r, e and s, not on q. (The field norm is positive
or negative; either works for divisibility.)

## Exhausting the templates

For an all-primitive family with differing crossings at value 1,
choose a form with the rightmost such crossing. Every other factor
is at least 1 at that point and one is larger, so the first norm
obstruction applies there. If all crossings coincide, the
smallest-slope resultant argument applies.

For two factors, treat each possible primitive index separately.
If the crossings differ, the other line has value different from
1 at the designated crossing, so the first obstruction applies.
Otherwise use the one-slope resultant argument. There are finitely
many possible e and s; take the finite union of the corresponding
prime divisors. Because the fixed slopes are positive, only finitely
many parameters can give a prime in that finite union.

Primitive-residue setup and prior sufficient period criteria:
[A note on Agrawal conjecture](https://eprint.iacr.org/2009/008.pdf),
Propositions 3.1 and 3.2. The new reduction here uses a norm-one
element in the maximal real subfield and a nonvanishing resultant.
No priority or unrestricted conjecture claim is made.
