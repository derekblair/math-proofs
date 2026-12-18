# Effective finiteness of affine counterexample families at r=5

Status: written proof, not independently formalized in Lean. This
rules out infinite families of a specific form, not individual
counterexamples and not the general conjecture.

Let p_i(t)=a_i t+b_i with fixed positive integer a_i and integer b_i.
Restrict to integer t at which the p_i are distinct odd primes other
than 5. Write N=product p_i and assume N is nonsquare modulo 5;
otherwise N satisfies the exception in Agrawal's primality conjecture.
Use the integer remainders R(i,epsilon) of LINEAR-FAMILY-OBSTRUCTION.md.
The conclusions below strengthen the previous O(p_i) order bound
by examining the two quadratic order factors separately.

## Local finiteness at an inert factor

Fix an index i, put q=p_i(t), and suppose q is inert (2 or 3 modulo 5).
If the test holds at N, reduction modulo q and reversal of the
automorphism X -> X^q reduces the local exponent from N to
m=N/q, by the same Frobenius argument as in SEMIPRIME-CONTENT.md.
Because N and q are both nonsquares modulo 5, m is 1 or 4 modulo 5.
The same two-coordinate calculation, valid for any odd exponent m
coprime to 5 and not only for prime exponents, gives
`w^((m-1)/2)=±1` in F_(q^2). In particular `ord(w) | m-1`.

Put f=3-w. Then `5=w^(q+1)` and `f^2=w^(q-1)`. Hence
`ord(5) | gcd(q-1,m-1)` and `ord(f^2) | gcd(q+1,m-1)`.
The template gives these exact modular identities:

```
a_i^(k-1)*(m-1) = R(i, 1) mod (q-1)
a_i^(k-1)*(m-1) = R(i,-1) mod (q+1).
```

For each j other than i, reduce
`a_i*p_j=a_j*(q-b_i)+a_i*b_j`
modulo q−epsilon and multiply. No cancellation or invertibility
assumption on a_i is needed.

It follows that:

- If `R(i,1) != 0`, then `q | 5^abs(R(i,1)) - 1` because
  the order of 5 divides the fixed remainder.
- If `R(i,-1) != 0`, then `q | L_(2*abs(R(i,-1))) - 2`,
  where L_j is the jth Lucas number (L_0=2, L_1=1). Indeed,
  the order of f² divides that remainder. In characteristic zero,
  the norm of `(f²)^d-1` is `2-L_(2d)`, and its reduction
  vanishes if f^(2d)=1 modulo q.

Both integers on the right are nonzero. Thus **one nonzero
remainder at a designated inert index is enough** to force a finite
set of candidate q, and hence a finite set of parameters. This does
not need a generic lower bound for the order of w.

## Two consequences

1. **All-inert affine families.** For every nontrivial fixed family of
   distinct lines, some designated index has a nonzero remainder for
   at least one sign by the extremal-crossing argument in
   LINEAR-FAMILY-OBSTRUCTION.md. If all prime values are inert, that
   index is inert and the fixed-integer criterion applies. Therefore
   no such family contains infinitely many degree-five counterexamples.
2. **Every affine semiprime family, with no inert ordering
   hypothesis.** For two distinct prime factors and a nontrivial test,
   exactly one is inert. At that index, the other linear form cannot
   equal 1 at both distinct roots where the inert form equals ±1, since
   the other form has positive slope. Thus at least one fixed remainder
   is nonzero. Apply the criterion for each of the two possible inert
   indices; the union of two finite sets is finite.

A similar argument handles a mixed family if every allowed inert
assignment includes at least one obstructed index. The result does
not address freely varying forms, nonlinear families, or the
unrestricted conjecture.
