# An affine-family finiteness theorem for every prime r = 1 mod 4

Status: written proof with exact arithmetic controls. Not Lean-checked.
No claim is made about the unrestricted Agrawal primality conjecture.

## The theorem

Fix a prime r congruent to 1 mod 4, and distinct integer affine forms
P_i(t)=a_i*t+b_i, with a_i>0. Consider integer parameters for which all
P_i are distinct odd primes coprime to r. Call a parameter a hit if
the polynomial congruence (X-1)^N=X^N-1 holds modulo (N,X^r-1), for the
product N of the prime values. This includes the n^2=1 exception.

1. If all factors are primitive modulo r, there are only finitely many
   hits from any such fixed family with at least two forms.
2. For two distinct forms it is enough that at least one of the two
   prime values is primitive modulo r; there are still finitely many hits.

In both cases a specified affine prime factor at each hit must divide
one of finitely many explicitly constructible, nonzero integers
depending only on the forms and r. In particular these are effective
statements, not a prime-tuple heuristic. They generalize the degree-five
quadratic argument, and do not follow merely from using a sufficient
upper bound on the full cyclotomic period.

## The two local norm factors

Suppose q=P_i(t) is primitive modulo r and put m=N/q. Let x be the
class of X in the field F_q[X]/Phi_r(X), of degree r-1 because q is
primitive. Write u=x-1. The full congruence implies the local one
u^(qm)=x^(qm)-1. Inverting Frobenius gives u^m=x^m-1.
Choose e between 0 and r-2 such that m=q^e modulo r; then
x^m-1=(x-1)^(q^e), so ord(u) divides m-q^e.

Let zeta be a complex primitive rth root, S the nonzero squares
modulo r and T their complement. In the cyclotomic integers put

```
gamma  = product_(a in S) (zeta^a - 1)
gamma' = product_(a in T) (zeta^a - 1).
```

These algebraic integers lie in the quadratic subfield fixed by S.
They are real and positive because -1 belongs to S and each factor
can be paired with its complex conjugate. They are conjugate over Q
and their product is Phi_r(1)=r. They are unequal: if equal, both
would be rational and their square would be r.

Upon reduction at q with zeta sent to x, the reductions g and g' satisfy
g=Norm(u from F_(q^(r-1)) to F_(q^2)) and g'=g^q. Thus g is a power
of u, because the even powers of q enumerate S. The full field
norm of u is r, and the ratio g'/g is another power of u. Its
norm down to F_q is 1, so its order divides q+1. Both g and g'
are nonzero because their product is r mod q. Consequently

```
ord_Fq(r)    | gcd(q-1,m-1),
ord_Fq2(g'/g)| gcd(q+1,m-(-1)^e).
```

The m-residue follows by reducing q^e modulo q-1 or q+1.
These are necessary consequences of the original test, not
substitutes for it.

## The fixed-integer obstruction

At the root where q=epsilon in {1,-1}, use the fixed integer

```
D(i,epsilon,e) =
   product_(j != i) (a_j*(epsilon-b_i)+a_i*b_j) - a_i^(k-1)*epsilon^e .
```

Modulo q-epsilon this equals a_i^(k-1)*(m-epsilon^e). The proof
is to multiply the identity
a_i*P_j(t)=a_j*(q-b_i)+a_i*b_j over j other than i and reduce.
No division modulo q±1 is needed.

If D(i,1,e) is nonzero, q divides the fixed nonzero integer
r^abs(D(i,1,e))-1 by the first local order. If D(i,-1,e) is nonzero,
set s=abs(D(i,-1,e)); the second local order gives g'^s=g^s in F_(q^2).
Thus q divides the quadratic-field norm of gamma'^s-gamma^s.
That norm is a nonzero rational integer: the arguments are algebraic
integers, and the positive real gamma and gamma' are distinct. These
divisibilities each restrict q, hence t, to a finite set.

## Why a remainder must be nonzero

If all factors are primitive modulo r, each has odd discrete
logarithm to any primitive base q. Therefore e for the cofactor
m has parity k-1, independent of t and the index. If the roots at
which the forms equal -1 are not all identical, choose an index i
with the leftmost such root. Every other form is at most -1 there,
with at least one strictly smaller. Their product has absolute
value greater than 1, so the negative-sign remainder is nonzero.
Otherwise all negative roots coincide. If the positive roots are
not all identical, the rightmost positive root gives the same
strict absolute bound. If both root sets are singletons, all forms
are identical since they pass through the same two points.
The chosen index is primitive for every allowed hit.

For two distinct forms, consider either possible primitive index.
At its two sign roots, for both remainders to vanish the other line
would have to take the values ((-1)^e,1), in increasing order of
argument. When e is even this contradicts positive slope. When e
is odd the two lines then coincide. Thus for each of the two
possible indices and each parity there is a nonzero remainder.
A finite union of the resulting candidate sets proves the claim.

## Context

For the preceding cyclotomic period heuristic and the primitive
residue setup, see Proposition 3.1 and Proposition 3.2 in
[A note on Agrawal conjecture](https://eprint.iacr.org/2009/008.pdf).
The new step here is taking separate local norms to convert an
affine remainder into a fixed nonzero integer, rather than assuming
the sufficient period bound is achieved. There is no general
counterexample, novelty-priority, or Lean verification claim.
