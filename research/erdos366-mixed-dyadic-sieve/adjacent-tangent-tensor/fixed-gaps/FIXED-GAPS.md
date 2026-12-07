# Exact fixed-gap search, including squarefull endpoints

For any fixed nonzero integer gap \(\ell\), list the ordered pairs
\((n,n+\ell)\) of positive \(k\)-full integers with both endpoints
at most \(X\). The deterministic bit time is soft-\(O_{k,\ell}
(X^{10/(10k+9)})\) for every fixed \(k\ge3\), and
soft-\(O_\ell(X^{1/3})\) for \(k=2\).
These are search bounds, not claims to improve more recent upper
bounds for the number of pairs; they imply the corresponding
counting bounds, but the converse does not supply an efficient
algorithm. The gap is fixed, not arbitrary input of unrestricted
bit-length.

## Extending the higher-fullness search

Use the [adjacent dispatcher](../k-full/ALL-KFULL.md) unchanged.
A viable dyadic box now requires its two value intervals to
contain some pair at signed distance \(\ell\), and comparability
of their lower products still holds for sufficiently large scale.
If \(u,v\) are opposite leading bases in the fixed-kernel branch,
\(\gcd(u,v)^k\mid\ell\), and for the two ratio pairs in the tensor
branch their respective original gcd powers divide \(\ell\).
After continued fractions or exact polynomial recovery has found
the reduced ratios, reconstruct each positive numerator/denominator
pair by trying the finitely many divisors of \(|\ell|\) as common
multipliers. Check the exact original signed gap and both dyadic
boxes. This only multiplies time by a gap-dependent constant.
The underlying rational errors and Taylor residuals are now bounded
with constants depending on \(|\ell|\), but still of order \(N^{-1}\),
so both the exact rational LLL and the Wronskian sublevel estimates
are unchanged. This also justifies the fixed-kernel continued
fraction recovery using the reduced denominator. The independent
batched membership branch tests the shifted neighbor instead of
distance one. Dedupe the reconstructed ordered pairs.

## The squarefull endpoint case

Use the two exponents 2 and 3. Let \(a,g\) be the total normalized
logs of the square and cube bases, respectively, and \(m=a+g\).
Their actual weight budget is \(2m+g\le2\).
For \(g\le1/3\), fix the two cube bases and solve
\(K u^2-L v^2=\ell\) with \(K,L\) positive cubes. The reduced square
ratio obeys
\[
  |u/v-\sqrt{L/K}|
    = \frac{|\ell|}{K v^2(u/v+\sqrt{L/K})}.
\]
If \(KL>4\ell^2\), Legendre's criterion applies directly (and
reduction only weakens the required denominator bound), so the
ratio is a convergent of a sufficiently accurate rational
approximation to \(\sqrt{L/K}\). Its original gcd divides
\(|\ell|\); reconstruct and verify as above. If \(KL\le4\ell^2\),
there are only finitely many forms, depending on the fixed gap.
Writing \(D=KL\) gives \(x^2-Dy^2=K\ell\) with \(x=Ku,y=v\).
For square \(D\), solve by all divisor pairs of the fixed nonzero
right-hand side. Otherwise use any fixed positive norm-one unit
\(\eta>1\) in \(\mathbb Z[\sqrt D]\) (found by the continued fraction
for \(\sqrt D\)). Multiply a positive real solution \(x+y\sqrt D\)
by a power of \(\eta\) to bring its real value into \([1,\eta)\);
its conjugate is then also bounded since their product is
\(K\ell\). So all reduced integral representatives are in a fixed
finite box, enumerable directly. Positive solutions up to the
cap come from at most \(O_\ell(\log X)\) unit shifts per representative.
Enforce \(K\mid x\) and verify all range and sign conditions.
The fixed-kernel choice therefore costs soft-\(O_\ell(N^g)\).

For \(g>1/3\), use the rank-four tangent tensor from the adjacent
proof but now for the two remaining exponent classes 2,3 and with
no fixed variables. Both orientations give distinct curve powers,
since \(2/3\) and \(3/2\) are nonintegral. The scale perturbation
is valid, because \(m\le1-g/2<5/6\). Choose the independent ratio from
the smaller of the two scale products. Put \(t=\min(a,g)\); since
\(2a+3g\le2\), we have \(t\le2/5\). One interval then contributes
\(O(1+N^{t-1/3})\) scaled Farey pieces, and total exponent is
\[
  m/3+\max(0,t-1/3).
\]
If \(t\le1/3\), this is at most \(1/3\). Otherwise it is at most
\(t-g/6\le5t/6\le1/3\). In the exceptional case when both linear
coefficient polynomials of the associated rank-four relation
vanish at some independent ratio, use the elementary exact
fixed-kernel recovery for the dependent ratio: the square case
is just the preceding Pell branch, and the cubic case has
product of scales \(\le N^{2/3}\) so ordinary Legendre recovery
suffices. Enumerate the two original gcd multipliers as above and
check the original equation to remove spurious candidates.

## Comparison and checks

Blomer–Schöbel's [2013 counting theorem](https://projecteuclid.org/journals/functiones-et-approximatio-commentarii-mathematici/volume-49/issue-2/Twins-of-powerful-numbers/10.7169/facm/2013.49.2.12.pdf)
is fixed-gap and gives exponents above \(61/180\) for \(k=2\)
and \(0.2665,0.21,0.174\) for \(k=3,4,5\).
[Reuss's squarefull counting bound](https://arxiv.org/abs/1212.3150)
and [Plymesser's October 2026 squarefull counting preprint](https://hexagonmath.org/pdf/2611.00602v1)
give much smaller exponents for consecutive squarefull pairs; the
latter claims \(1/4+\varepsilon\) under formalized theorem inputs.
Squarefull containment means it also bounds the number of adjacent
cubefull pairs. These are comparisons of scope, not a complete
priority survey, and the counting estimates are not assumed here.

`python budget.py` checks the squarefull dispatcher's two-region
cost inequalities on an exact rational grid and checks the gcd
restoration rule on small literal fixed-gap pairs for all \(2\le k\le5\).
These controls do not implement the outer Pell or lifted tensor
dispatcher, establish a new checked cutoff, or constitute Lean.
