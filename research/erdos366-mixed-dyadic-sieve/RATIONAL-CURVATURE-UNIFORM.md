# Uniform cubefull norm search in expected X^(5/18+o(1)) time

**Theorem.** Given positive binary integers \(B,X\), find the least
positive integer \(t\) with \(t^2+B\le X\) cubefull, or certify none.
In the nontrivial range \(B<X\), the Las Vegas expected bit time is
\(X^{5/18+o(1)}\), uniform in \(B\), without ERH or class-group
computation. For oversized input add the time to parse and compare it.
This beats direct cube-root norm enumeration; it does not replace the
stronger fixed-form bound in [the previous result](PROJECTIVE-LATTICE-DEFINITE-FORMS.md).
It is not a fastest-known or priority claim, an unbounded Erdős #366
proof, a Lean proof, or a runtime benchmark.

## Rational rows and full-modulus residue filtering

Factor \(B=AD^2\) with \(A\) squarefree. For factorization use the
rigorous expected-subpolynomial
[Lenstra–Pomerance theorem](https://www.cs.umd.edu/~gasarch/TOPICS/factoring/rigorous.pdf#page=28).
For each possible \(g=\gcd(t,D)\), set \(d=D/g,\ Y=\lfloor X/g^2\rfloor\)
and \(M=Ad^2\). Search \(w=t_0^2+M\) with \(t_0=t/g>0\),
\(\gcd(t_0,d)=1\), and \(w\le Y\).

Outside primes dividing \(g\), every positive valuation of \(w\) must
be at least three. For each prime dividing \(g\) try a factor of
exponent 0, 1 or 2, using the actual low valuation if it is 1 or 2.
Their product is \(C_0\). Every integer at least three is a
nonnegative combination of 3, 4 and 5, so every valid \(w\) is
represented as \(C_0 n_3^3 n_4^4 n_5^5\). There are only
\(X^{o(1)}\) gcd and exceptional-product branches. Select a largest
\(n_e\) as the free variable \(u\), fix the other two integers, and
write \(C=C_0\prod_{j\ne e}n_j^j\), \(L=\lfloor(Y/C)^{1/e}\rfloor\).
The exact equation is \(t_0^2+M=C u^e\), \(1\le u\le L\).
Keep only boxes where the fixed integers can be no larger than \(L\).

Reject a row with \(\gcd(C,d)>1\) because any primitive \(w\) is
coprime to \(d\). Thus \(v_p(M)\in\{0,1\}\) for \(p\mid C\).
If \(v_p(M)=1\), a root of \(t_0^2\equiv-M\pmod{p^a}\)
exists only for \(a=1\), when it is zero. Otherwise the roots are
units: at most two for odd \(p\) and four for \(p=2\). Use
fixed-degree finite-field root finding and simple Hensel lifting
at odd primes; at 2 use binary digit lifting with at most four
survivors per level. Factoring \(C\) and combining the local roots
by CRT gives a subpower number of \(r\) **modulo the full modulus
\(C\)**. Write \(t_0=r+Cz\). The case \(C=1\) has one unrestricted
residue.

## Exact tangent-strip search for cubic and quartic rows

For \(e=3,4\), adapt the tangent-lattice framework of
[Elkies](https://arxiv.org/abs/math/0005139). Fix a CRT residue
\(r\) and let \(f(u)=(\sqrt{Cu^e-M}-r)/C\).
Compute \(a=\lceil(M/C)^{1/e}\rceil\) by integer comparisons;
test \(u=a\) separately when in range. Treat the remaining
integers in shells \(u-a\in[V,2V)\) for dyadic \(V\ge1\), clipped
to \(u\le L\). Let \(U=a+2V\), at most a constant times \(L\)
on a nonempty shell. The radicand is at least
\(CVu^{e-1}\), by factoring \(u^e-(M/C)\). Differentiating gives
\[
 |f''(u)|=O_e\!\left(C^{-1/2}U^{(e-1)/2}V^{-3/2}\right).
\]
The term with a single square-root denominator is bounded by
\(O_e(C^{-1/2}U^{(e-3)/2}V^{-1/2})\), which is no larger
because \(V\le U\).

Set \(H=\lfloor(CV^3/U^{e-1})^{1/6}\rfloor\) by integer comparison.
If \(H<2\), inspect each integer in the shell; the number is
\(O(1+C^{-1/6}U^{(e-1)/6}\sqrt V)\).
Otherwise use blocks of length at most \(H\). At the left
endpoint \(u_0\), approximate the value and derivative by
rationals to absolute error \(1/(100H^2)\). An explicit
construction is to approximate the square root of the positive
integer \(Cu_0^e-M\) from below by a multiple of
\(1/Q\), with \(Q=1000 C u_0^{e-1}H^2\), using integer
square rooting. The approximate root is at least \(1/2\),
so the reciprocal in the derivative can also be approximated
to the required precision. All bit lengths are polynomial in
the input length. Taylor's theorem and the choice of \(H\)
place the graph within \(O_e(1/H)\) of the rational line
\(z=\ell(u)\) on the whole block.

The rational affine map
\[
 (u,z)\longmapsto
 ((u-u_0)/H,\ H(z-\ell(u)))
\]
maps that strip to a bounded rectangle and maps \(\mathbb Z^2\)
to a translated lattice of determinant one. Exact binary Gauss
reduction finds a first basis vector of length \(O(1)\).
The transverse coordinate is its determinant pairing divided by
the covolume; evaluating on four rectangle corners gives an
interval containing only \(O(1)\) integers. This bounds the
number of lattice lines to check. Substituting a line into
\((r+Cz)^2+M=Cu^e\) gives a nonzero polynomial of degree at most
\(e\): varying \(u\) leaves its leading degree-\(e\) term, and
constant \(u\) leaves a nonconstant quadratic in \(z\).
Isolate and verify all integer roots with exact fixed-degree
arithmetic, then apply the block, residue and original bounds.

The count of blocks on this shell is
\(O(1+C^{-1/6}U^{(e-1)/6}\sqrt V)\); all shells and residues
therefore cost \(X^{o(1)}(1+C^{-1/6}L^{(e+2)/6})\) per row.
For \(e=5\), simply test the square for each \(1\le u\le L\).
Verify the original norm's cubefull property, the gcd,
positivity, and the exact equation before minimizing \(g t_0\).
These checks make the result independent of overcoverage in any
strip. The factorization cost per returned row candidate is
subpolynomial and is included in the bound.

## Summing the rows

Stream dyadic boxes for the fixed integers, using their lower
endpoints to decide feasibility and bound the row cost; \(C\)
only changes by a constant factor within a box. Let \(u_j\)
be the logarithmic size of a fixed integer, \(s=\log_X C\),
and \(l=\log_X L\). Up to the dyadic constant,
\(u_j\le l,\ s\ge\sum j u_j,\ e l+s\le1\).
The baseline number of tuples in a cubic or quartic box has
exponent at most \(1/6\), since \(6(u_i+u_j)\le e l+i u_i+j u_j\).
After adding the normalized strip cost, the other box exponent is:

* \(e=3\): \(u_4/3+u_5/6+5l/6\le5/18\);
* \(e=4\): \(u_3/2+u_5/6+l\le1/4\);
* \(e=5\), direct scan: \(u_3+u_4+l\le1/4\), since \(u_3\le l\).

There are only polylogarithmically many boxes and \(X^{o(1)}\)
offset branches. Thus \(5/18\) bounds the complete expected bit
time. The elementary enumeration of all \(3,4,5\)-power norms,
by contrast, scans \(X^{1/3+o(1)}\) candidate norms.

## Exact controls

From the `rational-curvature/` directory run
`congruence.py`, `normalized_fast.py`, `normalized_quick.py`
and `end_to_end.py` with Python. The fixtures use direct local
enumeration or line enumeration where indicated to independently
check coverage, and do not benchmark the full asymptotic algorithm.

Independent exact check counts: 20,799 full-modulus root/CRT
cases, 1,152 normalized strip rows (2,520 Gauss blocks), 200
cubic/quartic polynomial-root rows (196 Gauss blocks), and 312
end-to-end cases with 111 positive answers. Corrected partition
lengths use the exponent e−1 throughout.
