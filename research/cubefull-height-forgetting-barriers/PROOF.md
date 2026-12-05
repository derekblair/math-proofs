# Three scoped obstacles to breaking exponent 0.23 for adjacent cubefull listing

No improved global exponent or conjecture resolution. These are exact mathematical limitations of three candidate recovery mechanisms, not a lower bound for adjacent cubefull listing or for any specific completed implementation. The arbitrary-coefficient examples below are not cubefull witnesses, and no claim is made about actual LLL factor selection in #285.

## 1. Eliminating radial heights removes almost all modular filtering

A fixed-class row has \(K a^p b^q-L c^p d^q=\epsilon\), where \(\epsilon=\pm1\) and distinct p,q in {3,4,5} are coprime. At an odd prime \(\ell\), modulo \(A=\ell^k\), restrict to all four coordinates being units and use \(X=a/c,Y=b/d\). The exact equation is
\[
 c^p d^q(KX^pY^q-L)=\epsilon .
\]
On the unit group \(U_A\), the map \((c,d)\mapsto c^p d^q\) is a surjective homomorphism: choose integers m,n with pm+qn=1 and lift u via c=u^m,d=u^n. Every unit output has exactly |\(U_A\)| preimages; this uses no cyclic-group assumption. Thus a ratio pair is permitted iff \(KX^pY^q-L\) is a unit. When K,L are both \(\ell\)-units, exactly \((\ell-1)\) equal-size classes of \(X^pY^q\bmod\ell\) occur, and just one fails, giving ratio density \(1-1/(\ell-1)\), independent of k. When exactly one coefficient is an \(\ell\)-unit, all unit ratio pairs pass. Both nonunits exclude the entire row and never matter for a truly coprime coefficient pair. The sign of the gap does not affect any of this. At 2, both coefficients odd exclude the unit torus, which is why the statement explicitly separates this prime from the odd-prime product.

For a CRT product \(M\le N^{C}\) of odd prime powers, the combined density in the full ratio torus is at least
\[
 \prod_{\ell\mid M}(1-1/(\ell-1))\ge \exp(-O_C(\sqrt{\log N}))=N^{-o(1)}.
\]
For an elementary proof, split primes at \(\sqrt{\log N}\). At most that many small primes contribute factors at least one half; the other primes each contribute log loss \(O(1/\sqrt{\log N})\) and their number is \(O_C(\log N)\). Higher prime powers do not lower the local ratio density. This is a uniform-density budget barrier, not an equidistribution theorem for actual dyadic fractions; an algorithm using correlations between torus residues, interval occupancy and actual integer radial heights is not excluded. Non-torus congruences or finite primes already known to divide coefficients can also carry information.

## 2. Positive smooth planted gap rows may still have a single rational orbit at infinity

Runge-type replacements for the integral weighted gap lift deserve scrutiny. Over Q, the usual sufficient Runge condition on the pole divisor requires more than one Galois orbit for ordinary integrality at the infinite place; see Bilu–Parent, [Runge's method and modular curves](https://arxiv.org/abs/0907.3306), also [Variations on a theme of Runge](https://doi.org/10.5802/jtnb.634). The following explicit family shows that no such orbit count follows just from fixed bidegree, genus one, and a positive point in a gap-one row.

Choose any positive integer pairs (a,c),(b,d) with \(\gcd(ab,cd)=1\), and a prime r dividing a. Write \(X_0=a/c,Y_0=b/d\). Choose positive K,L with \(K a^p b^q-L c^p d^q=1\) by the Bezout progression. L is automatically an r-unit; because \(c^p d^q\) is an r-unit, the progression for K permits choosing K an r-unit as well. Define
\[
 B=X_0^2(1+rY_0^2)+rY_0^2,\qquad
 G(X,Y)=X^2(1+rY^2)+rY^2-B.
\]
Then \(G(X_0,Y_0)=0\), \(B>0\), and \(\nu_r(B)\ge1\): X0 is r-divisible, c,d are r-units and Y0 is r-integral. Equality holds if r does not divide b, but is not needed. The compactification of G has smooth geometric genus one: projection to Y is the double cover \(X^2=(B-rY^2)/(1+rY^2)\), with four simple pairwise distinct zeros/poles. Directly, the finite branch points are smooth by the nonzero Y derivative after clearing the chart, including the X-infinity chart at poles. At Y infinity the two X points satisfy \(X^2=-1\), and the X derivative is nonzero. The four odd-order branch divisors also show absolute irreducibility.

Let \(F_0=KX^pY^q-L\). Its two boundary cusps (X=0,Y=∞) and (X=∞,Y=0) do not meet G: the relevant homogeneous chart evaluations are r and 1 respectively. Write \(W=L/K\), choose m,n with pm+qn=1, and parametrize the torus \(F_0=0\) by \(X=W^m z^q,Y=W^n z^{-p}\). This is an isomorphism of the toric curve with G_m because p,q are coprime; all powers of W are r-units. Restriction gives
\[
 z^{2p}G(W^m z^q,W^n z^{-p})
 = W^{2m} z^{2(p+q)}+rW^{2(m+n)}z^{2q}-B z^{2p}+rW^{2n}.
\]
The four exponents are distinct. Clearing denominators by r-units gives an Eisenstein polynomial at r, irreducible over Q and separable in characteristic zero: the constant rW^(2n), not the middle coefficient B, has valuation exactly one. To see this is the **entire boundary of the basic integral gap lift**, use the Segre–Veronese closed embedding of G into projective space by all bidegree-(p,q) monomials H in the homogeneous coordinate pairs. The homogeneous gap form F is a linear form in those coordinates; on the affine chart F≠0 the coordinate functions are H/F. They take the integer values H/epsilon on actual rows. This chart of the projective embedding is exactly G minus the zero divisor of F, because the embedding is closed, the affine chart is the projective hyperplane complement, and the chart is dense in the embedded irreducible curve. Thus its projective closure is the embedded G and its smooth completion has no other points at infinity. Every point of F=0 is a pole for at least one basic coordinate H/F because the Segre–Veronese sections H have no common zero. Higher filtered functions H/F^k, with H of bidegree (pk,qk), cannot add poles away from F=0: numerator and denominator are sections of the same line bundle and the denominator is nonvanishing there. In particular the bare affine X,Y charts are *not* the integral model in this statement. Since the binomial cusps do not meet G, the 2(p+q) boundary points of the basic affine gap lift are precisely the toric intersection points above, all in one rational Galois orbit. This shows the standard multi-orbit sufficient condition cannot be assumed, even for planted large positive gap-one rows with smooth degree-(2,2) auxiliary and actual integer primitive pairs. It does not show such a G is selected by #285, and the positive K,L may fail to be powers of the fixed cubefull class. It also does not rule out variants of Runge or effective determination using extra geometric or arithmetic information.

## 3. Primitive leading-monomial Coppersmith determinant is too large at balance

The gap row decouples modulo K to \(c^p d^q\equiv u\bmod K\) with a unit u. Let C,D bound the unknown positive c,d. In the usual triangular family generated by
\[
 K^{m-j}(x^p y^q-u)^j x^{i-pj}y^{t-qj},\qquad
 j\le\min(m,\lfloor i/p\rfloor,\lfloor t/q\rfloor),
\]
each evaluation at an actual modular solution is divisible by \(K^m\). After coefficient scaling by C,D and triangularizing in positive monomial order, the relative diagonal entry at leading monomial \(x^i y^t\) (dividing by \(K^m\)) is \(C^iD^t/K^j\). If \(C^pD^q\ge K\), every such ratio is at least 1 by i≥pj,t≥qj. Therefore this family cannot obtain the standard strict subunit normalized volume that would force a sufficiently small auxiliary. In the balanced (3,4) row fixing fifth powers, C,D≈\(N^{1/12}\) whereas \(K≈N^{5/12}\), so \(C^pD^q/K≈N^{1/6}\). Smaller supports or more native shifts do not change the sign for this diagonal family. A different coordinate representation, a multi-congruence lattice with other generator ideals, or a proof based on individual successive minima rather than the determinant may still work; no assertion that Coppersmith methods in general fail.

## Quantitative target left open

The balanced region has held-out class f=1/6 and a constructive outer cost h≈0.031. Thus breaking 0.23 needs deterministic per-row aggregate recovery costing below \(N^{0.23-f-h}\) *per outer strip on average* (about \(N^{0.03233}\)), rather than the existing generic bidegree-(2,2) mixed charge around \(N^{(1/6-h)/4}\approx N^{0.0339}\). An algorithm that visits or proves empty all relevant strips must be charged: a counting upper bound on occupied strips alone does not imply a faster exact listing algorithm. Specific routes still open: obtain a power saving from simultaneous actual radial heights on CRT torus fibres in the primitive row, or construct a genuinely faster deterministic bounded integral-point solver for the generic smooth degree-(2,2) gap lift without a Runge orbit assumption. The three results above isolate why simple projection, a standard sufficient orbit condition, and the monomial-shift determinant each miss that target. The 0.2317 result is unchanged.

Companion standard-library source cubefull-height-forgetting-barriers-control.py verifies 216 local rows / 54,648 literal unit ratio checks / 522 radial group fibres; 90 positive planted genus-one row controls with exact Eisenstein valuations; and 158,592 integer triangular diagonal inequalities. The finite tests are checks of the mechanisms; the proofs, not the tests, supply the unrestricted statements.
