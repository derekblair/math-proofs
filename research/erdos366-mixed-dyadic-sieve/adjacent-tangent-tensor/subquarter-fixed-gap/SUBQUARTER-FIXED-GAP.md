# Sub-quarter enumeration for every fixed nonzero cubefull gap

Fix a nonzero integer \(\ell\). The
[sub-quarter adjacent algorithm](../subquarter-proof/PROOF.md)
also lists the ordered pairs \((n,n+\ell)\) of positive cubefull
integers with both endpoints at most \(X\) in expected
\(O_{\ell,\varepsilon}(X^{247/1000+\varepsilon})\) bit operations
for any fixed \(\varepsilon>0\). The gap is fixed in advance,
not an arbitrary additional input growing with \(X\). This note
does not assert an implementation, stronger cutoff, priority,
Lean proof, or a resolution of existence at any gap.

The dyadic profile constraints are unchanged. Viable endpoint
boxes must be within \(|\ell|\), giving comparable lower products
for sufficiently large scales. For any two normalized retained
ratios, the error from the exact gap remains \(O_\ell(N^{-1})\).
All Taylor and lattice estimates allow this fixed-factor slack.
The smaller-endpoint branch already tests \(n+\ell\). In the
cube-only continued-fraction and rank-four tangent branches use
reduced opposite ratios; the original opposite-pair gcd powers
divide \(\ell\), so enumerating fixed divisors restores all
valid original base pairs and verifying their actual gap
removes all spurious candidates.

The modular branch has row \(K U^p-L V^q=\ell\).
Reject if \(\gcd(K,L)\nmid\ell\), and otherwise divide all
coefficients by this gcd. This changes the logarithmic
exponents by \(O_\ell(1/\log N)\). In the normalized row,
\(K\) is invertible modulo \(L\), so the required root equation
is a fixed-degree congruence \(U^p\equiv m\bmod L\) where
\(m\equiv K^{-1}\ell'\). At a prime divisor \(r\) of \(L\),
the valuation of \(m\) capped by its modulus exponent is that
of the fixed \(\ell'\). This introduces no cost exponent:
if modulus \(r^e\) has \(e\le v_r(\ell')\), all roots are the
multiples of \(r^{\lceil e/p\rceil}\), a constant count
depending on \(r,\ell'\). If \(e>v_r(\ell')=d\), a solution
requires \(p\mid d\); substitute \(U=r^{d/p}V'\), solve a
unit root equation modulo \(r^{e-d}\), and enumerate its
\(r^{d-d/p}\) lifts in the remaining \(V'\) digits. The
nonunit overhead is bounded in terms of the fixed gap,
and all other prime powers are the original unit case.
Thus the modular exponent and exact rational box certificate
apply with only fixed constants.

For the high-rank branch, normalize each original ratio by
its own opposite-pair gcd, which ranges over fixed divisors
of \(\ell\). In lattice-reduced coordinates the transformation
is integral unimodular, so primitive pairs stay primitive.
The recovered affine problem has a fixed nonzero gap
\(\ell/(d_1^p d_2^q)\) for any chosen compatible gcds \(d_1,d_2\);
incompatible gcds are rejected. The Segre–Veronese gap slice
is the same nonzero projective chart with a different constant,
and its degree is unchanged. Rational components give the same
binary homogeneous equation with a different nonzero constant
on the right; the genus, root multiplicities and resulting
degree argument are unchanged. Rechecking the reconstructed
original endpoints certifies completeness and exactness.
The factors from \(\ell\) do not affect the dispatcher exponent.

The control script checks the local nonunit lifting identity
against literal roots in prime power moduli, including primes
dividing the exponent.
