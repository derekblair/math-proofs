# Corollary: every fixed positive definite binary quadratic form

Fix integral \(a,b,c\) with \(a>0\) and \(\Delta=4ac-b^2>0\), and fix \(k\ge2\). For positive binary \(D,X\), the least positive \(t\) such that \(Q(t,D)=a t^2+b tD+cD^2\le X\) is \(k\)-full, or absence of any, can be determined in the same Las Vegas expected \(X^{\rho_k+o(1)}\) bit time as the imaginary-quadratic-ordinate theorem (in the nontrivial range \(\Delta D^2\le4aX\); add polynomial input length otherwise). This is a corollary of the proven norm search with a fixed finite exceptional prime set, not a new assertion about variable forms, indefinite forms, or unrestricted consecutive powerful values.

Write the fixed number \(\Delta=A h^2\) with \(A>0\) squarefree. Then
\[
 4a Q(t,D)=(2at+bD)^2+A(hD)^2.
\]
Run the norm method with ordinate \(hD\), cutoff \(4aX\), signed real coordinate \(T=2at+bD\), and additional exact requirements \(T\equiv bD\bmod 2a\) and \(T>bD\). Search for least accepted \(T\), not least \(|T|\), as this is the same as least positive \(t\). In the ideal, real-intercept and lattice steps the sign of the real coordinate is immaterial. The single \(T=0\) possibility can be tested directly if it satisfies the congruence and strict inequality; its candidate norm is \(A(hD)^2\), whose factorization uses only the known D and fixed constants.

Relative to the norm theorem, add the primes dividing \(4a\) to the exceptional set in every gcd branch \(g=\gcd(T,hD)\). Represent and check the primitive norm exactly as before; at an exceptional prime accept only if \(2v_p(g)+v_p(N(w))-v_p(4a)\) is zero or at least \(k\). At all other primes the numerator and original Q valuations agree. Enlarging the fixed exceptional set by those primes does not change the exponent: there are a constant number of extra low-exponent ideal offsets, and the dyadic tuple and modular determinant bounds depended only on the class representatives' fixed denominators, the field and \(k\), not on the scaled norm multiplier or which exceptional norms passed the final exact tests. As always, no Lean or literature-optimality claim.

Run `python definite_forms_reduction_control.py` for 810 exact reduction
checks across ten fixed forms. The comparison includes 90 accepted negative
coordinates and 78 accepted zero coordinates. It checks the signed map
and valuation correction with exact arithmetic, not the cost of the
asymptotic ideal/lattice backend.
