# An exact-period obstruction for linear families at degree five

Status: written proof and exact cross-checks. Not a proof or counterexample
to Agrawal's primality conjecture, and not kernel-checked in Lean.

The 2002 Agrawal–Kayal–Saxena question asks whether the congruence
`(X-1)^N = X^N-1` modulo `(N, X^r-1)` can hold at a composite
`N` coprime to the prime `r`, with `N^2 != 1 mod r`. This note
addresses only `r=5`, distinct odd prime factors inert modulo 5,
and families given by fixed positive-slope linear forms. The
standard [Lenstra–Pomerance construction criteria](https://eprint.iacr.org/2009/008.pdf)
(see the paper's Proposition 3.2) use the sufficient period
`10(p^2-1)`. The obstruction below uses the exact period, which can
be strictly smaller. It does not restrict arbitrary choices of prime
factors or nonlinear parametrizations.

## Exact local criterion

Write `p_i=a_i t+b_i` with positive integer `a_i` and integer
`b_i`. For a prime-producing integer parameter `t`, suppose the
`p_i` are distinct odd primes, each 2 or 3 modulo 5, and their product
`N` is 2 or 3 modulo 5. In the field
`F_p[X]/(X^4+X^3+X^2+X+1)` (irreducible because the order of `p`
modulo 5 is 4), let `x` be the class of `X` and let `h_p` be
the multiplicative order of `u=x-1`. Frobenius gives
`u^(p^2)=x^(-1)-1=-x^(-1)u`, so `h_p | 10(p^2-1)`. Also
`Norm(u)=5` by multiplying the four conjugates and evaluating the
cyclotomic polynomial at 1. In particular, `5^h_p=1 mod p`.

For every `p=p_i`, there is a unique odd `e=e_i` in `{1,3}`
with `p^e=N mod 5`. Frobenius gives `u^(p^e)=x^N-1`, so the
congruence mod `p` and the cyclotomic polynomial is equivalent to
`h_p | N-p^e`. The quotient at `X=1` holds automatically. The two
polynomial factors are coprime mod `p` since `p != 5`, and the
prime factors of `N` are distinct, so the full congruence holds
if and only if these period divisibilities hold at every factor.

## Explicit remainder at either sign

Let `k` be the number of forms. For each `i` and
`epsilon in {-1,1}` define the integer

```
R(i,epsilon) =
  product_{j != i} (a_j*(epsilon-b_i) + a_i*b_j) - a_i^(k-1).
```

It is zero exactly if the product of the other forms equals 1 at
the rational point `t=(epsilon-b_i)/a_i`. If `d_i=10(p_i^2-1)/h_p`,
the local test implies `p_i^2-1 | d_i*(N-p_i^e)`. Modulo
`p_i-epsilon`, multiply the latter difference by `a_i^(k-1)`.
For `j != i`, the identity
`a_i*p_j=a_j*(p_i-b_i)+a_i*b_j` reduces it to the factor in
the remainder. Because `e` is odd and `p_i=epsilon` in this
residue ring, the resulting remainder is `epsilon*R(i,epsilon)`.
Therefore **`p_i-epsilon | d_i*R(i,epsilon)`**.

If `R(i,epsilon) != 0`, this gives the exact upper bound
`h_p <= 10*abs(R(i,epsilon))*(p_i+epsilon)`.
If both remainders at the same index are nonzero, then both
`p_i-1` and `p_i+1` divide
`d_i*R(i,-1)*R(i,1)`. As their gcd is 2, dividing out gives

```
h_p <= 20*abs(R(i,-1)*R(i,1)).
```

Thus that form can take only finitely many permissible prime
values, since `p_i | 5^h_p-1` and the positive exponent is bounded.
This conclusion concerns the exact period; it does not assume that
the sufficient Lenstra–Pomerance period is sharp.

## An obstruction exists for every nontrivial family

If the roots where a form equals -1 are not all identical, pick
a form with the leftmost such root. Every other form is <= -1 at
that point, and at least one is < -1, since all slopes are positive.
The product of their absolute values exceeds 1, so that form has
a nonzero negative-sign remainder. Similarly the rightmost root
where a form equals +1 gives a nonzero positive-sign remainder if
those roots do not all coincide. If both root sets coincide as
singletons, every line passes through the same two points, so the
forms are identical.

Consequently every nontrivial fixed family has **some fixed index**
at which any counterexamples must have `h_p=O(p)), rather than
the generic sufficient scale of order `p^2). For families with
a double obstruction at one index there are only finitely many
possible parameters. This includes the case where a single form
attains both extremal roots and neither root set is a singleton.
No obstruction has been shown for arbitrary variable coefficients,
a nonlinear family, reducible cyclotomic factors, or other degrees.

## Verification and scope

The auxiliary exact checker exercises the integer remainder identity
and verifies its obstruction on deterministic synthetic families.
These checks are not a Lean proof, nor a counterexample search in an
unsearched numerical range. The fixed-index period loss is a barrier
to a particular construction method, not a conjecture resolution.
