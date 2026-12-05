# Every fixed power threshold: exact finite Gaussian-ordinate search

**Theorem.** Fix an integer \(k\ge2\). A positive integer is \(k\)-full if every prime dividing it has valuation at least \(k\). Given positive binary integers \(D,X\), find the least positive \(t\) such that \(t^2+D^2\le X\) is \(k\)-full, or certify that none exists, in Las Vegas expected bit time \(X^{\rho_k+o(1)}\), where
\[
 \rho_k=\max_{2\le s\le k}\frac{2(s-1)}{s(2k+s-1)}.
\]
This assumes \(k\) fixed; hidden constants need not be uniform in \(k\). Exact output, not a heuristic. Scope: finite supplied-ordinate search, not unrestricted consecutive \(k\)-full integers or any unbounded conclusion, and not a literature-optimality or Lean claim. The first values are \(\rho_2=1/5,\rho_3=1/6,\rho_4=3/22,\rho_5=3/26\). If the factorization of \(D\) must be obtained deterministically, the stated Las Vegas **row search** still applies with additive \(D^{1/4+o(1)}\) via [Costa–Harvey](https://arxiv.org/abs/1201.2116), or \(D^{1/5+o(1)}\) via [Harvey–Hittmeir](https://arxiv.org/abs/2105.11105). Explicitly \(\rho_k<1/8\) for \(k\ge5\); the older deterministic factorization bound gives the **overall** upper exponent \(\max(\rho_k,1/8)\), not \(\rho_k\), unless one uses the alternative below.

The exponent is for the nontrivial range $D^2<X$. Outside it the algorithm rejects after reading and comparing the input; a polynomial in the input bit lengths can be added to cover arbitrary encodings.

## Valuations, all gcds, and bounded offsets

Reject if \(D^2\ge X\). For each divisor \(g\mid D\), put \(d=D/g,Y=\lfloor X/g^2\rfloor\), and search exactly the primitive pairs \(t_0,d\) with \(t=gt_0\). The original value is \(g^2(t_0^2+d^2)\). No rational inert prime can divide the norm of the primitive Gaussian integer \(w=t_0+i d\). Every split prime dividing this norm has all its valuation on one of the two Gaussian conjugate primes in \(w\): otherwise their product, the rational prime, would divide both coordinates. At 2 the primitive norm is odd if the parities differ and has valuation exactly 1 if both are odd. The Gaussian valuation at the unique prime \(1+i\) equals that rational norm valuation.

For \(p\nmid g\), positive primitive norm valuations must already be at least \(k\). For odd split \(p\mid g\), enumerate in a fixed factor \(C\) either no offset, or a power of exponent \(1,\ldots,k-1\) of either Gaussian prime above \(p\). The unit case includes any actual valuation at least \(k\); the other choices cover all acceptable positive lower valuations. For \(2\mid g\), use the two possibilities \(1,1+i\); for \(2\nmid g\), use only 1 because valuation 1 cannot be \(k\)-full. Inert \(p\mid g\) requires \(2v_p(g)\ge k\); reject the whole branch otherwise. For every generated norm, explicitly verify \(2v_p(g)+v_p(N(w))\ge k\) at primes dividing \(g\), as well as primitivity and norm/positivity. Thus no offset choice incorrectly permits valuations below \(k\) in the original value.

After removing low exponents accounted for by \(C\), every remaining positive Gaussian-prime exponent \(a\) is at least \(k\). For \(a=qk+r\), \(0\le r<k\), \(q\ge1\), put the prime to power \(q\) in \(\alpha_k\) if \(r=0\). Otherwise use power \(q-1\) in \(\alpha_k\) and power 1 in \(\alpha_{k+r}\). Unique factorization in \(\mathbb Z[i]\) therefore gives some representation
\[
 w=C\varepsilon\prod_{j=k}^{2k-1}\alpha_j^j.
\]
The converse outside the exceptional primes holds because each nonzero Gaussian valuation of the product is at least \(k\), and rational norm valuations cannot be smaller. Offsets and divisor branches number at most \(\tau(D)(2k-1)^{\omega(D)}=D^{o(1)}\) for fixed \(k\).

## Row bound for arbitrary fixed degree \(e\)

Choose a free factor of largest norm, with exponent \(e\) in \([k,2k-1]\). Fix the remaining \(k-1\) factors and the unit, obtaining \(w=K z^e\). Reject any fixed \(K\) with \(\gcd(N(K),d)>1\). The [projective-lattice algorithm](PROJECTIVE-LATTICE.md) applies without change to any fixed \(e\): the two chart derivative identities remain valid, good-prime roots are found by the same fixed-degree finite-field split, and singular primes always belong to the fixed divisor set of \(e\); their losses together reduce the determinant by at most \(e\). It costs
\[
 X^{o(1)}\left(1+(Y/N(K))^{1/(2e)}d^{-1/2}\right)
\]
per row. Fixed-degree line restriction cannot vanish identically after subtracting \(d>0\), by the same distinct homogeneous real linear factors.

A real-approximation companion costs \(\widetilde O(1+(d/|K|)^{1/e})\) per row for every fixed \(e\ge2\), including \(e=2\). To handle potentially large angular error uniformly, rotate \(z=p+i q\) to \(q\ge1, |p|\le q\) and absorb the unit. Write \(\Lambda=\max(1,\lceil d/|K|\rceil)\). For \(q\le 4\Lambda^{1/e}\), isolate roots of the degree-\(e\) polynomial in \(p\) separately for each \(q\); there are only \(O_e(\Lambda^{1/e})\) such \(q\). The univariate polynomial is not identically zero by the same line argument. On remaining dyadic denominator blocks \(q\asymp Q\), \(d/(|K||z|^e)\le 1/2\). The nearest real zero angle of the binary form is at distance at most \(\pi/(6e)\); therefore cotangent has bounded derivative on the arc from the chart to that zero, and \(|p/q-r|=O_e(\Lambda/Q^e)\) for one of a bounded number of real slopes \(r\). Compute each slope to error \(O(Q^{-2})\), choose a continued-fraction convergent \(a/b\) of this approximation with \(b\le B=\min(Q,\max(1,\lfloor\sqrt{Q^e/\Lambda}\rfloor))\), using the last such convergent; then \(|br-a|=O(1/B)\). The transverse integer \(bp-aq\) lies in \(O_e(1+\sqrt{\Lambda}/Q^{(e-2)/2})\) possibilities, at most \(O_e(1+\Lambda^{1/e})\) by \(Q\gg\Lambda^{1/e}\) and \(e\ge2\). Exact univariate line solving handles each possibility. Thus the minimum of the two row times is bounded by
\[
 X^{o(1)}\left[1+N(K)^{-1/(2e)}\min\{d^{1/e},Y^{1/(2e)}d^{-1/2}\}\right].
\]

## Sum over the rows

A dyadic box of fixed Gaussian norms \(U_j\) has \(O_k(\prod_{j\ne e}U_j)\) fixed tuples. Only boxes whose norms can be completed by a largest free norm beneath \(Y\) are needed. Generate them subject to \(\max_{j\ne e}U_j^e\prod_{j\ne e}U_j^j\le O_k(Y)\), then stream the Gaussian integer pairs in each individual box. A disk or annulus can be scanned through its containing integer square at \(O(U_j)\) cost; no extra power of \(Y\) for indexing. For any order of these norms with the free norm first, write the vector of log norms as a nonnegative combination of indicators of initial segments of length \(s\) in that decreasing order. For a segment containing the free exponent and other exponent sum \(J\), the ratio of the fixed tuple count exponent to the cutoff exponent is \((s-1)/(e+J)\), maximized for fixed \(s\ge2\) by the \(s\) smallest available exponents \(k,\ldots,k+s-1\). The singleton free segment contributes zero. This proves the baseline \(Y^{\rho_k}\) per box.

For the extra term in the row bound, the corresponding density ratio on a segment is \((s-1-J/(2e))/(e+J)\), because each fixed exponent \(j\) contributes \(1-j/(2e)>0\). The maximum of the minimum's two terms occurs at \(d=Y^{1/(e+2)}\), giving an additional exponent \(1/[e(e+2)]\). For \(s\ge2\), the resulting combined exponent is
\[
 \frac{s-1-J/(2e)}{e+J}+\frac{1}{e(e+2)}
 =\frac{s-1}{e+J}+\frac{1}{2(e+J)}-\frac{1}{2(e+2)}
 \le\frac{s-1}{e+J}\le \rho_k,
\]
since \(J\ge k\ge2\). For \(s=1\) it is \(1/[e(e+2)]\le 1/(2k+1)\le\rho_k\). The ratio for any admissible vector of log norms is a convex combination of segment ratios with weights from their cutoff contributions. The fixed offset \(C\) may be ignored in this bound because it only reduces the budget and increases \(N(K)\). The number of boxes is polylogarithmic for fixed \(k\). This finishes the row search complexity.

Factor just the supplied ordinate once. In the Las Vegas model, [Lenstra–Pomerance, Theorem 10.5](https://www.cs.umd.edu/~gasarch/TOPICS/factoring/rigorous.pdf#page=28) gives a rigorous complete prime factorization in expected \(\exp((1+o(1))\sqrt{\log D\log\log D})=D^{o(1)}\) bit time; there is no heuristic or unproved assumption here. A random quadratic nonresidue found by exact Euler-criterion verification yields a square root of \(-1\) at each split prime with expected polylogarithmic cost, then the Gaussian gcd gives the factor above it. These preprocessing steps do not change the exponent. The two alternative **deterministic preprocessing** bounds given above are valid but do not derandomize the fixed-degree finite-field root search.

For comparison with an endpoint-catalogue scan, there are already \(\lfloor X^{1/k}\rfloor\) perfect \(k\)-th powers through \(X\), while \(\rho_k<1/k\). This is a comparison to that scan strategy, not a lower bound for the problem.

The formula is easy to evaluate: extend the segment-length expression to real $s$ and differentiate. Its unique positive maximum occurs at $1+\sqrt{2k}$, so it suffices to check the neighboring integers clipped to $[2,k]$.

## Replay

Run `python fixed_k_projective_control.py` from this directory. The exact replay uses bounded scans of the integer line parameters, rather than the asymptotic polynomial-isolation backend. It compares 161 complete problem instances for $k=2,\ldots,8$ with literal trial-factor scans. There are 74 positive answers and 42 nonprimitive minima. This control tests the valuation/offset reconstruction and projective lattice completeness end to end, not the stated asymptotic running time. The main cubefull companion separately tests exact polynomial line solving.
