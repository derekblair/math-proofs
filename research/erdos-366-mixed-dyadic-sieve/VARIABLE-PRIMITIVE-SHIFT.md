# Uniform finite cubefull search with an input Gaussian ordinate

**Theorem.** Given binary \(D\ge1\) and \(X\ge1\), find the least positive \(t\) such that
\[
 \gcd(t,D)=1,\qquad t^2+D^2\le X,\qquad t^2+D^2\text{ is cubefull},
\]
or certify none, in deterministic bit time
\[
 \widetilde O\!\left(X^{1/6}+D^{1/3}X^{1/21}
      +D^{1/4}X^{5/56}+D^{1/5}X^{13/120}\right)
\]
and polylogarithmic workspace. One may instead stream all witnesses with repetitions. In particular the exponent is \(1/6\) for \(D\le X^{7/24}\) and at most \(3/14\) over the entire nontrivial range \(D<\sqrt X\). The input ordinate need not be factored; the result concerns only the primitive slice. The fixed-\(D\) algorithm [proved here earlier](GAUSSIAN-SQUARE-FIRST.md) had no such uniform input-ordinate bound. Direct scanning over \(t\) uses up to order \(\sqrt X\) endpoint candidates, and enumeration of the cubefull norms uses up to order \(X^{1/3}\) endpoint candidates. These are baseline comparisons, not elapsed-time or literature-optimality claims.

## Exact factorization reduction

If \(D^2\ge X\), return none. For a primitive pair \((t,D)\), any common Gaussian prime of \(t+iD\) and \(t-iD\) divides 2. If \(t,D\) are both odd then \(v_2(t^2+D^2)=1\), so no cubefull norm arises. Otherwise the conjugates are coprime. No inert rational prime divides \(t+iD\): such a prime would divide both coordinates. Thus the rational valuations at all primes in the norm agree with individual Gaussian-prime valuations in \(t+iD\). As in the square-first algorithm, cubefullness is equivalent to a factorization
\[
 t+iD=\varepsilon\,\alpha^3\beta^4\gamma^5 .
\]
Necessity follows by Gaussian unique factorization and taking residues modulo three of each valuation; conversely a product of these powers always has cubefull norm. We still explicitly verify primitivity of the reported coordinates.

Choose the free factor to have largest norm, with exponent \(e\) in \(\{3,4,5\}\). Let \(U,V\) be the norms of the two fixed factors with their respective exponents \(i,j\), the two exponents other than \(e\). For fixed factors up to units, form \(K\) from their powers and one of the four total units, so \(N(K)=U^i V^j\). A free factor can be rotated into \(z=p+iq\) with \(q\ge1,\ |p|\le q\), absorbing the rotation in the total unit. The norm cutoff and the equation \(\operatorname{Im}(Kz^e)=D\) remain exact. The two fixed rows can be streamed with the same norm relaxations as in the earlier proof: require \(\max(U,V)^e U^i V^j\le X\). A fixed factor of norm \(U\) need only be tried up to \(X^{1/(e+i)}\), and then \(V\) is bounded by the smaller of the two resulting power bounds. There are \(O(UV)\) pairs in each dyadic norm box; gcd pruning is optional. No arithmetic black box for factoring the ordinate is used.

## Bounded intercepts replace the fixed-ordinate small-denominator scan

Let \(\Lambda=\max(1,\lceil D/\sqrt{N(K)}\rceil)\) and divide positive denominators into dyadic blocks \(Q\le q<2Q\) under their actual norm cutoff. A block with even its largest possible norm too small is skipped: every solution has \(D\le |K|(2\sqrt2 Q)^e\). In particular any potentially nonempty block has \(Q\gg_e\Lambda^{1/e}\).

For any solution, let \(\phi\in[\pi/4,3\pi/4]\) be the argument of \(z\). Choose the nearest zero angle \(\phi_0\) of \(\operatorname{Im}(Kz^e)\). The sine equation and the principal arcsine bound give
\[
 |\phi-\phi_0|\le \frac{\pi}{2e}\frac{D}{|K||z|^e}.
\]
This is at most \(\pi/6\), so \(\phi_0\in[\pi/12,11\pi/12]\) and \(r=\cot(\phi_0)\in[-4,4]\). Along this arc \(|(\cot)'|\le 15\); consequently \(|p/q-r|\le 8\Lambda/q^e\). The candidates for \(r\) are the real roots of \(\operatorname{Im}(K(r+i)^e)\). They are simple and spaced by at least \(\pi/e\) (the derivative magnitude of cotangent is at least one between their upper-half-plane angles). A constant rational sign grid and bisection locate each to error at most \(1/(64Q^2)\).

Choose the denominator scale
\[
 B=\min\{Q,\max(1,\lfloor\sqrt{Q^e/\Lambda}\rfloor)\}.
\]
A last convergent \(a/b\) of the rational slope approximation with \(b\le B\) satisfies \(|b r_{\rm approx}-a|\le 1/B\), possibly exactly zero. For every wanted \(p,q\), the integer \(bp-aq\) is bounded in absolute value by
\[
 8b\Lambda/Q^{e-1}+2Q/B+1 .
\]
In the uncapped regime this is \(O_e(1+\sqrt{\Lambda}/Q^{(e-2)/2})\); if \(B=Q\) it is \(O_e(1)\). The case \(Q^e/\Lambda<1\) has \(B=1\) and the feasible-block lower bound gives \(O_e(\Lambda^{1/e})\) directly. Thus the total number of lines per block is \(O_e(1+\Lambda^{1/e})\).

For each bounded intercept, solve \(bp-aq=\ell\) by a modular inverse and substitute its integer parametrization into the original equation. This gives a fixed-degree polynomial in the line parameter. It cannot be identically zero after subtracting nonzero \(D\): on a line through the origin the homogeneous form is a multiple of the \(e\)-th power of the parameter (or zero), and on a different line at most one distinct homogeneous linear factor becomes constant; that constant is nonzero. The others give positive degree. Fixed-degree exact real-root isolation and checks of integers in the resulting intervals use polylogarithmic time per line. Check the original equation, chart, sign, norm, and gcd. The row time is therefore \(\widetilde O(1+(D/|K|)^{1/e})\), with absolute constants depending only on the fixed exponent. This argument needs no assumption that the equation's solutions are ordinary continued-fraction convergents.

## Sum the row penalties

The base count over all dyadic boxes is \(\widetilde O(X^{1/6})\), as before. The extra box cost for \(e\) is bounded by
\[
 D^{1/e}U^{1-i/(2e)}V^{1-j/(2e)} .
\]
Here the two exponents on \(U,V\) are positive. Take each order of these two log norms, then express the two sorted logs as nonnegative combinations of suffixes on the three logs ordered with the free norm largest. The one-coordinate suffix contributes zero to the numerator; the two-coordinate suffix gives the ratio \((1-i/(2e))/(e+i)\) for whichever fixed exponent occupies the second-largest norm; the three-coordinate suffix contributes \((2-(i+j)/(2e))/12\). The maximum over the two possible fixed orders and these suffixes is
\[
\begin{array}{c|ccc}
 e&3&4&5\\\hline
 \text{maximum}&1/21&5/56&13/120 .
\end{array}
\]
This bounds each dyadic cost, so summing polylogarithmically many boxes gives the stated result. Taking \(D\le X^{7/24}\), or merely \(D<\sqrt X\), yields the respective simplified exponents. All intermediate values have polynomial bit length in \(\log X+\log D\), the streams need no global table of rows, and the reference only retains a local row's output. The stated workspace bound uses streaming individual roots and aggregating the least value rather than storing all row witnesses; the small replay materializes row sets for differential checks.

This does not treat nonprimitive pairs (some rational valuations then distribute across conjugates), does not give a new cutoff for unrestricted [Erdős #366](https://www.erdosproblems.com/366), and is not verified in Lean.

## Exact controls

The Python/SymPy companion uses exact integer and rational arithmetic. It checks 72 planted and 54 random rows against literal scans, tests three larger rows that exercise the polynomial-isolation path, and runs 13 full searches against trial factorization. Mixed cubic and quartic Gaussian factors deliberately plant the least solutions t=1,069 at D=1,558 through X=3,570,125 and t=2,251 at D=2,318 through X=10,440,125. This is a reference correctness test, not a claim that the exponent is attained empirically at small cutoffs.

~~~sh
python variable_shift_control.py
~~~
