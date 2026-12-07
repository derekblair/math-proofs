# Deterministic \(X^{10/(10k+9)}\) adjacent search, every fixed \(k\ge3\)

Given \(X\) and fixed \(k\ge3\), list all positive consecutive pairs
of \(k\)-full integers with both endpoints at most \(X\), in deterministic
soft-\(O_k(X^{10/(10k+9)})\) bit time. A positive integer is \(k\)-full
when every prime dividing it occurs to exponent at least \(k\).
This extends [the cubefull tangent proof](../ADJACENT-TANGENT-TENSOR.md)
to every fixed \(k\ge3\). It improves our [general kernel-pairing
exponent \(2/(2k+1)\)](../../../erdos-366-mixed-dyadic-sieve/SYMMETRIC-CF.md)
for the same finite search. It does not assert a best-known bound, an
unbounded existence result, or Lean verification.

## Decomposition and two preliminary choices

Represent each integer by \(\prod_{j=k}^{2k-1}n_j^j\), using at each
prime its exponent modulo \(k\) and assigning the rest to \(n_k\).
Stream dyadic boxes for the \(2k\) bases of the two endpoints.
There are \(\log^{O_k(1)}X\) boxes. Let \(N\) be the larger of the
two lower endpoint products; if the product intervals permit an
adjacency then both lower products and both true endpoints are
within constant factors of \(N\) (bounded \(N\) is direct).
Normalize all lower-scale logs by \(\log N\).
Let \(m\) be the total of all logs, \(a\) the total for the
two \(k\)-power bases, and \(q=m-a\).

Fix non-leading kernels and apply continued fractions to the
ratio of the two leading bases. As in the cubic proof, they are
coprime at a genuine solution; their product of scales is at most
\(N^{2/k}\), so the error \(O((u/v)/N)\) is within Legendre's bound
for fixed \(k\ge3\) and sufficiently large \(N\). Compute rational
approximations and verify exactly. This costs soft-\(O(N^q)\) per box.

Alternatively enumerate the smaller endpoint Cartesian product,
at cost at most \(N^{m/2}\) tested neighbors, and batch testing.
Sieve primes through \(Y=\lfloor X^{1/(2k+1)}\rfloor\). The primorial
remainder-tree test checks valuations of all these primes and removes
their powers. The residual has prime multiplicity at most \(2k\).
It is \(k\)-full iff it is 1 or an exact \(j\)-th power with
\(k\le j\le2k\): a qualifying residual has at most two primes and both
have exponent exactly \(k\) if both occur. Fast exact roots and the
batch arithmetic cost soft-linear in the number of tested records
plus soft-\(O(X^{1/(2k+1)})\) sieve/preprocessing time. This overhead is
below the theorem's exponent.

## Two variable exponent classes suffice

Let \(s_1,s_2\) be the total normalized log sizes of the two
exponent classes \(k+1,k+2\), and \(h\) the total over all
classes greater than \(k+2\). Fix all non-leading classes except
the larger of \(s_1,s_2\). Define
\[
 f=h+\min(s_1,s_2),\qquad g=\max(s_1,s_2),\qquad q=f+g.
\]
Here \(f\) pays for all fixed non-leading integer variables. The
actual dyadic weight budget implies
\[
 km+q+f+h\le2,\qquad 3f\le q+f+h,
\]
because the extra weights beyond \(k+1\) contribute at least
\(s_2+2h\), and \(f\le g+h\).
For every choice of fixed variables the remaining equation is
\(K u^k v^r-L u'^k v'^r=\pm1\) with \(r=k+1\) or \(k+2\).
Both possible ratios \(r/k\) and \(k/r\) are nonintegral, since
\(k<r<2k\). This is the only exponent arithmetic needed for the
distinct Wronskian powers in the tangent proof. Fixed constants may
depend on \(k\).

The rank-four tensor has cost exponent \(f+(a+g)/3=(m+2f)/3\).
As in the cubic case, orient the independent coordinate toward the
smaller pair of scales. Its log is at most \(2/(2k+1)<1/3\),
by the weights at least \(k,k+1\). The four-dimensional sublevel
cover therefore requires \(O_k(1)\) subintervals at Farey spacing.
The small perturbation condition holds because \(a+g\le2/k<1\).
When both polynomial coefficients vanish at an isolated independent
ratio, use the same leading-ratio continued-fraction principle on
the other pair; both exponents are at least three.

Put \(R=10/(10k+9)\). Use any of those three preliminary methods
whose exponent is at most \(R\). Otherwise \(m\ge2R\),
\(q\ge R\), and \(2f\ge3R-m\). Thus
\[
 g\le2-km-2f-h\le2-7R\quad (k=3),
 \qquad g\le2-(2k+1)R=8/(10k+9)\quad(k\ge3).
\]
Use the rank-six tensor with the non-leading pair as independent
coordinate. Its Taylor perturbation condition is
\(a+2g\le(2+(k-1)g)/k<1\), from the actual \(k,k+1\) budget.
The deterministic local exponent including Farey subdivision is
\[
 E=\frac{m+q+3f}{5}+\max(0,g-1/5).
\]
For \(k\ge4\), the latter term vanishes. In the no-penalty case,
\(q+f\le2-km\) and \(f\le(2-km)/3\) give
\[
 E\le 2/3+(1/5-k/3)m
 \le 2/3+(1/5-k/3)(2R)=R.
\]
For \(k=3\) the same holds if \(g\le1/5\). Otherwise
\[
 E=(m+6q-2f-1)/5
 \le(11-17m-8f)/5
 \le(11-13m-12R)/5
 \le(11-38R)/5<R,
\]
using \(q+f\le2-3m\). These cases exhaust the boxes.
All comparisons can be made exactly by clearing constant denominators
of log-scale expressions, and output duplicates can be removed by
deterministic sorting. The full dispatcher remains a proved algorithm,
not an end-to-end implementation or a performance benchmark.

The standard-library replay `python verify_budget.py` checks 997 values
of the symbolic exponent inequalities and, for each \(k=3,\ldots,7\),
compares the decomposition and primorial/residual membership rules
against literal trial valuation for all 100,000 positive integers.
These independently test membership and dispatcher arithmetic, not
the complete higher-\(k\) tangent implementation.
