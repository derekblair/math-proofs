# Uniform deterministic cubefull norm search in \(X^{136/619+o(1)}\) bit time

Given positive binary integers \(B,X\), find the least positive \(t\)
with \(t^2+B\le X\) cubefull, or certify its absence. In the nontrivial
case \(B<X\) the deterministic bit bound is \(X^{136/619+o(1)}\), uniform
in \(B\). For oversized inputs the algorithm only needs to read and
compare them. This improves the expected \(5/18\) exponent of the
[previous uniform result](../RATIONAL-CURVATURE-UNIFORM.md), and the
simpler deterministic \(2/9\) bound below. It is not the two-consecutive-
cubefull algorithm, a best-known claim, a Lean proof, or a resolution of
Erdős #366.

## Lifted shell solver

Use the earlier full-modulus CRT reduction unchanged, including
\(B=AD^2\), the \(g=\gcd(t,D)\) branches, \(d=D/g\), \(Y=\lfloor
X/g^2\rfloor\), the optional factor \(C_0\) at primes of \(g\), and
\(M=Ad^2>0\). For each \(C_0,n_3,n_4,n_5\) search by holding two
\(n_j\) fixed and writing \(t_0^2+M=Cu^e\), where \(e\in\{3,4,5\}\),
\(u=n_e\) and \(C=C_0\prod_{j\ne e}n_j^j\). We clip the search to the
chosen dyadic interval for \(u\), its upper endpoint \(W\), and the
cap \(Cu^e\le Y\). Rows with \(C>Y\) are discarded before any
precomputation involving primes of \(C_0\).

For each feasible residue \(r\bmod C\) put \(t_0=r+Cz\).
Test \(a=\lceil(M/C)^{1/e}\rceil\) directly when in the interval, then
split the positive side into shells \(u-a\in[V,2V)\) with dyadic
\(V\ge1\). On a nonempty shell \(U=a+2V=O(W)\). The function
\[
 q(w)=\sqrt{(w^e-M/C)/C}
\]
has an analytic branch on the complex disk of radius \(V/4\) centered
at any real block origin \(u_0\) in the shell. All radicand roots have
real part at most \(\alpha=(M/C)^{1/e}\), so the disk avoids the roots;
we choose the branch positive on the real shell. Factoring by
\(w-\alpha\) shows \(|w^e-M/C|=O_e(VU^{e-1})\) on the disk. Thus
\(|q(w)|=O_e(P)\), where \(P=C^{-1/2}U^{(e-1)/2}\sqrt V\).
Cauchy's bound gives Taylor coefficients \(O_e(P(4/V)^i)\) and the
corresponding convergent-series remainder for \(0\le h\le V/8\).

Take a block \(u=u_0+h\), \(0\le h<H\le V/8\), with integer \(u_0\).
For positive fixed integers \(D,S\) with \(S\le D+1\) lift it to
\[
 (h,h^2,\ldots,h^D,z,hz,\ldots,h^{S-1}z)\in\mathbb Z^{D+S}.
\]
For the coordinate \(h^j z\), subtract the degree-\((D-j)\) Taylor
polynomial of \(q(u_0+h)-r/C\), multiplied by \(h^j\). This is an
affine function of the first \(D\) coordinates. The residual is
\(O_{D,S}(P H^{D+1}/V^{D-j+1})\).
All these subtractions and widths can be made rational: approximate
the Taylor coefficients of the algebraic function to absolute error
at most a sufficiently small constant times
\(P H^{D+1}/V^{D-j+1}\) divided by \(\max(1,H)^D\).
Use an outward rational upper bound for \(P\) within a fixed factor.
In a nontrivial row \(C\le X\), so \(P\ge X^{-1/2}\). All argument,
coefficient and required approximation bit lengths are polynomial in
\(\log X\) for the fixed menu. Standard exact square-root bisection
and the algebraic derivative recurrence suffice.

The residual transformation has determinant one. The volume of the
rational box for the lifted points is
\(O(P^S H^{L}/V^K)\), where
\(L=D(D+1)/2+S(D+1)\), \(K=S(D+1)-S(S-1)/2\).
Choose \(H\) as a sufficiently small constant times
\(\min(V,(V^K/P^S)^{1/L})\), rounded down. If it is below one, scan
the shell directly; otherwise the volume is less than \(1/(D+S)!\).
No \(D+S+1\) affinely independent integer points lie in that box,
since their simplex would have at least that volume. Find a point
by fixed-dimensional integer programming or stop if empty. Iteratively
enlarge its rational affine span; for each basis vector of the
integer-normal space use feasibility on both strict sides of its
current equation (each strict inequality on integral inputs is
converted to a closed inequality by adding 1). Within a fixed number
of feasibility calls, find an affine hyperplane containing all integer
points. This uses [Lenstra's theorem](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf),
with only polynomial bit lengths. A nonempty bounded box and fixed
dimension give polynomial-bit normals by rational linear algebra.

On lifted solutions the resulting equation is \(U_0(h)+V_0(h)z=0\)
for rational polynomials not both identically zero. Substitute to get
\[
 (rV_0-CU_0)^2+(M-C(u_0+h)^e)V_0^2=0.
\]
If \(V_0=0\) identically then \(U_0\ne0\); otherwise an identically
zero expression would make \(C(u_0+h)^e-M\) a rational-function square,
impossible because \(M>0\) makes every complex zero simple. This
also covers quartic rows. Recover all integer roots in the block by
exact fixed-degree root isolation and test the original equation;
doing so directly also handles any common zeros of \(U_0,V_0\).
The number of blocks (or literal tests in the small-width fallback)
is \(O(1+(P^S V^{L-K})^{1/L})\). Hence, per row and residue, time is
soft-\(O(1+C^{-\beta}W^\gamma)\), with
\[
 \beta=S/(2L),\qquad \gamma=1-K/L+e\beta.
\]

## Deterministic preprocessing and selection

Factor \(B\) once by [Harvey–Hittmeir](https://arxiv.org/abs/2105.11105),
cost \(X^{1/5+o(1)}\). For a given box and chosen free exponent,
sieve each fixed-coordinate range from 1 to its endpoint \(O(N_j)\).
Factor those fixed integers with the sieve, and precompute a quadratic
nonresidue for every odd prime in the sieve. The deterministic
\(O(\sqrt p\,\mathrm{polylog}\,p)\)-per-prime construction in the
[previous residue algorithm](../../erdos-366-mixed-dyadic-sieve/PROOF.md)
costs soft-\(O(N_j^{3/2})\) in total. Any additional prime of \(C\)
comes from \(C_0\) and divides \(g\). In a feasible row
\(p\le C\le X/g^2\) and \(g\ge p\), so \(p^3\le X\); these
\(X^{o(1)}\) exceptional primes cost only \(X^{1/6+o(1)}\).
They are already factored. Unit roots, the exponent-one nonunit case,
Hensel lifts and CRT use the previous algorithm; there are
\(X^{o(1)}\) roots per row. No separate factorization is required for
a hit. Outside primes of \(g\) its representation certifies that
any positive valuation is at least three. At primes of \(g\) check
the original valuation by division. Also check \(t_0>0\),
\(\gcd(t_0,d)=1\), the cap and the original norm. Return the least
\(gt_0\) over all hits.

As a simple dispatcher, use the largest free scale and degree pairs
\((D,S)=(8,5),(2,2),(5,3)\) for \(e=3,4,5\), respectively.
The fixed scales are bounded by \(X^{1/7}\). The exact maximal row
exponents (with clipped scale bounds) are \(107/486,2/9,9/44\):
for free log scale \(l\), each fixed log scale ranges from 0 to \(l\),
and the linear-fractional weighted ratio has its maximum at a
corner. Rounding and dyadic constants do not affect the exponent.
This gives deterministic \(2/9\), without using the certificate below.

For the stronger dispatcher, choose the free coordinate independently
in each dyadic box and let \(x_j=\log_X N_j\) for its lower scales.
We have \(3x_3+4x_4+5x_5\le1\); there are only polylogarithmically
many boxes. The upper scales are at most \(2N_j\). Ignoring subpower
factors, the available exponent for a fixed \(e,D,S\) is the maximum of:
1. \(b_e=\sum_{j\ne e}x_j\), the number-of-rows term;
2. \(A_{e,D,S}=\gamma x_e+\sum_{j\ne e}(1-j\beta)x_j\), the adjusted row term (using \(C_0\ge1\));
3. \(3x_j/2\) for each of the two fixed coordinates, to pay for exact sieving and nonresidues.

Within each \(e\), minimize item 2 over its fixed menu; then minimize
the above maximum over \(e\). These are comparisons of products of
fixed rational powers of integers and can be made exactly by clearing
their constant denominators. No floating point optimization is part
of the search. Choosing directly by upper cost sums instead only
changes constant factors.

For the bound, mark which of the four listed terms realizes the
maximum for each \(e\), giving 64 modes. For any given mode let
\(r\) be the dispatcher exponent at the current \(x\). For every
\(e\), \(r\) is at most the corresponding marked term. If the
marked term is item 2, \(r\) is at most each linear form
in its menu. A rational certificate for each mode gives
nonnegative weights totaling one on these inequalities. Their
weighted coefficient vector is at most
\(R(3,4,5)\) coordinatewise, with \(R\le136/619\). Therefore
\(r\le R(3x_3+4x_4+5x_5)\le136/619\), using \(x_j\ge0\).
The separately paid \(1/5\) and \(1/6\) exponents are smaller.
The complete menu is the union of pairs appearing in the certificates.
The stdlib script verifies all inequalities over exact fractions;
the historical floating-point discovery of coefficients is irrelevant
to correctness.

## Replays and limits

Run `python verify_dispatch.py` for all 64 exact dual certificates and
`node strip_controls.js` for the three simple-dispatcher maxima plus
13,680 rational Taylor bounds spanning all degree pairs used. These controls do
not implement the polynomial-time feasibility stage, extend a finite
cutoff, or benchmark the
end-to-end search. No Lean verification or priority claim.
