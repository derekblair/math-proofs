# Counting consecutive squarefull integers below the quarter power

Let \(S(X)=\#\{1\le n\le X:n\text{ and }n+1\text{ are squarefull}\}\);
squarefull means that every occurring prime has exponent at least
two. Unconditionally, for each \(\epsilon>0\),
\[
                 S(X)\ll_\epsilon X^{1211/5000+\epsilon}.
\]
Here \(1211/5000=0.2422\). A shorter argument without the weighted
recovery refinement gives exponent \(0.243\). These improve the
\(1/4\) exponent in the compared
[Plymesser preprint, Theorem 1.1](https://hexagonmath.org/pdf/2611.00602v1)
in the same counting problem. This is not an enumeration algorithm,
an asymptotic formula, a finiteness assertion, or a Lean result.
No literature priority is claimed pending wider independent review.

## A squareclass-sensitive Mordell bound

Write \(h_3(K)=|\mathrm{Cl}(\mathcal O_K)[3]|\).
For any nonsquare nonzero integer \(B\), put
\(K=\mathbb Q(\sqrt B)\), of fundamental discriminant \(\Delta_K\).
[Helfgott–Venkatesh, Corollary 3.11 and Lemma 4.1](https://arxiv.org/pdf/math/0405180)
give
\[
 \#\{(x,y)\in\mathbb Z^2:y^2=x^3+B\}
   \ll_\epsilon (2|B|)^\epsilon
        h_3(K)^{2\beta(0)/\log 3+\epsilon}.
\]
Indeed take \(S\) to contain infinity and primes dividing \(6B\).
The \(S\)-size and the rank contribution \(O(\omega(B)+1)\)
are absorbed by \((2|B|)^\epsilon\); the largest prime and
discriminant logarithms are also so absorbed. The remaining
rank term is \(2\log_3 h_3(K)\). The published value of
\(\beta(0)\) is about \(0.2782\).
Use [Ellenberg–Venkatesh, Proposition 2](https://math.stanford.edu/~akshay/research/sch.pdf),
\(h_3(K)\ll_\epsilon |\Delta_K|^{1/3+\epsilon}\), with
\(2\beta(0)/(3\log 3)<17/100\). The slightly weaker but convenient
bound is \((2|B|)^\epsilon|\Delta_K|^{17/100}\).
Compare [the previously published Mordell substitution argument,
Section 3 and Proposition 3.2](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/abs/squarefull-values-of-quadratic-polynomials/E81937AC83E913AD24B9CEF891E9666E).
The point here is to keep the *quadratic field* discriminant,
rather than replacing it by the entire coefficient \(|B|\).

In a dyadic shell represent \(n=d^3u^2\) and \(n+1=e^3v^2\)
with positive integers and \(d,e\) squarefree; the representation
is unique. Fix \(d,v\) and set
\[
       x=dv^2 e,\qquad y=d^3v^2u,\qquad B=-d^3 v^4.
\]
Then \(x^3-y^2=d^3 v^4\) exactly. The map on \((e,u)\)
is injective for fixed \(d,v\), and \(K=\mathbb Q(\sqrt{-d})\)
has \(|\Delta_K|\le4d\), independent of \(v\).
For the mirror fixing \(e,u\), the analogous coefficient is
positive and the corresponding field is \(\mathbb Q(\sqrt e)\).
The square positive twist when \(e=1\) is separated below.
All parameters and Mordell coefficients are polynomially bounded
in the shell's upper bound \(X\).

Write \(a=\log_X D\), \(b=\log_X E\), where \(D,E\) are
the scales of \(d,e\), and let
\(\bar u=(1-3a)/2,\ \bar v=(1-3b)/2\).
Fixing each pair and using the above count gives the two new
window exponents
\[
          \tfrac{117}{100}a+\bar v,\qquad
          \tfrac{117}{100}b+\bar u.
\]
At \((a,b)=(0,1/4)\) the first is \(1/8\). The opposite
endpoint is symmetric after using the positive Mordell twist.
In particular, the Mordell input needed at the corner is not
a uniform conjectural bound in the entire coefficient.

For the square positive twist when \(e=1\), separate the integer
kernel \(e=1\) before the window argument. Apply the all-coefficient
Mordell estimate of [Proposition 3.2 of the squarefull-values paper](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/abs/squarefull-values-of-quadratic-polynomials/E81937AC83E913AD24B9CEF891E9666E),
whose coefficient exponent is less than \(17/100\) and whose
statement includes every nonzero integer coefficient. For fixed
\(u\) this costs at most \(u^{4(17/100)+\epsilon}\), and summing
over \(u\) in its window costs \(X^{(42/25)ar u+\epsilon}\).
The older Pell count after fixing \(d\) is \(X^{a+\epsilon}\).
The minimum of these two bounds over \(0\le a\le1/3\) is bounded
above by the crossover \(21/88<0.2422\). This handles the split
squareclass without requiring any special convention in CM descent.
The case \(d=1\) has negative nonsquare coefficient and is already
covered by the main field bound; it can also use this fallback.

## Cover the remaining windows

For reference, set \(s=a+b,\ t=1-(3/2)s,\ m=(9/8)st\).
Use the exponent choices \(s,t,H_1,H_2,R,B_{\mathrm{red}}\)
from [Plymesser, Sections 3, 4, 6, and 7](https://hexagonmath.org/pdf/2611.00602v1).
The verifier spells out their formulas and enforces the same
thick gates for the determinant inputs, plus \(a,b\ge1/1000\)
for Reuss's bound. The new Mordell estimates have no such gate.
The two-gcd hypotheses in the older estimates follow from
\(\gcd(n,n+1)=1\). At a dyadic-scale endpoint the log coordinates
may differ from these exponents by \(O(1/\log X)\), changing
only constant factors; selected non-elementary boxes stay
bounded away from zero in all required scales.

The optional weighted determinant choice uses the
[filtered weighted recovery argument](https://github.com/derekblair/math-proofs/tree/8556dab898d5664a2f8de4c6e8f8573273cd65fe/research/erdos366-mixed-dyadic-sieve/adjacent-tangent-tensor/subquarter-2395)
with cube exponent \(p=3\) and square exponent \(q=2\).
On an absolutely irreducible mixed component of degrees
\((\alpha,\beta)\), its degree after lifting is \(d_*=q\alpha+p\beta\).
For \(\alpha+\beta\le6\), use exact bounds \(b_x,b_y\)
on the lengths in the short-coordinate-zero fibres.
At a torus fibre the \(\beta\) or \(\alpha\) potential
contacts are among roots of unity after normalizing one to 1.
The standard-library rank script checks maximal orders by testing
full Hermite rank modulo 1201 at all root subsets and order
compositions of the required total plus one. A full-rank minor
proves full rank in characteristic zero under cyclotomic reduction.
The cusp bound is \(\min(q\alpha,p\beta)\) if that number is
strictly smaller than \(pq\), the first possible exponent collision.
Otherwise the implementation simply uses \(d_*\), a trivial valid
fibre bound. Profiles of total degree at least seven have
\(d_*\ge16\), so their ordinary unweighted degree bound suffices.

For the low-degree profiles put
\(\gamma_x=\min(1/2,(d_*-b_x)/d_*)\) and
\(\gamma_y=\min(1/2,(d_*-b_y)/d_*)\).
The moment exponents \(\ell,t_\ast\) are the same as in
Plymesser's Theorem 6.3. The new mixed branch exponent, before
adding \(m\), is at most
\[
\frac{p(1-2\gamma_x)\ell+q(1-2\gamma_y)t_\ast+
      p\gamma_x(s-m)+q\gamma_y(t-m)}{d_*}.
\]
It follows by keeping the two independent penalties for weighted
short/long coordinate strata. The exponents of both lattice
moments are nonnegative and remain below one, so the tail and
Cauchy–Schwarz argument applies unchanged. The original axis and
rational-component counts suffice for the other factors; in
particular this argument is for **counting**, not a new runtime
claim for finding all points of these components.

For either certificate, subdivide the exact rational
\([0,1/3]^2\), upper-bound each eligible branch on a cell,
and retain a cell only when one whole-cell bound is at most the
target. The exact parabola maximum for \(m\) is included when
the sum interval crosses \(1/3\). All split children are
visited, without floating-point arithmetic or solver trust.
Finally sum over dyadic kernel windows and dyadic shells,
absorbing the logarithms in \(X^\epsilon\).

Replay the two certificates with:
 
    python3 fiber_p23.py
    python3 certify_elementary.py .243
    python3 certify_weighted.py .2422

The confidence limits are separate: the numerical covering and
finite-field matrices are exact; the analytic argument has
not been formalized or independently human reviewed.
