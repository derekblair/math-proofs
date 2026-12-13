# The local-density route cannot give arbitrarily sparse ordered r-full representations once r grows

Let T_r(X; a, M) count ordered r-tuples of positive r-full integers whose sum is at most X and congruent to a modulo M. A positive integer is r-full if all of its positive prime exponents are at least r.

**Theorem (written).** For each fixed r≥4 there are constants c_r,C_r>0 such that
T_r(X;a,M)≥c_r X/M whenever X≥C_r M^r and gcd(a,M)=1. For r≥5 the gcd condition can be removed. The constants do not depend on a, M or X. This is a statement about the number of ordered representations, not the number of distinct sums; it gives no lower density theorem for the distinct sums in Erdős #940. It contrasts with the cubic progression argument in Basile Beyer de Ryke, [A density deficit for sums of three cube-full numbers](https://arxiv.org/abs/2609.35772), and does not refute any distinct-value claim from that paper.

## 1. A finite family of coefficient vectors

Write C=(r−1)^r+1 and fix a threshold P0≥(8C)^2+2r. For p≤P0 put e_p=v_p(r), J_p=2e_p+1 and Q=∏_{p≤P0}p^J_p. For each residue A modulo Q construct one positive r-full coefficient vector d=(d1,...,dr), as follows. Work independently modulo p^J_p: if A is a unit, set d1≡A and all other d_j≡0; otherwise set d1≡A−1, d2≡1, and all others 0. Therefore all d1 are units at all small primes, and ∑d_j≡A. These prescriptions are either units or exact zero residues.

The prescriptions can be realized by r-full coefficients whose prime factors above P0 are pairwise disjoint. Choose each integer base t_j in the required CRT class modulo Q, and require t_j≡1 modulo each prime greater than P0 dividing an earlier base; the moduli are coprime. Choose positive representatives. Raise each base to a single fixed exponent L≥r with L≡1 modulo φ(Q), obtaining d_j=t_j^L. This preserves every prescribed unit or zero class and keeps large-prime divisors pairwise disjoint. The coefficient vectors over all A form a finite family. Every d_j x_j^r is r-full for x_j>0.

## 2. Uniform local lower bounds for the chosen vector

Fix a,M and take the vector corresponding to a modulo Q. Let N(p^k) count the residue vectors x modulo p^k with ∑d_j x_j^r≡a, and normalize by p^{k(r−1)}.

For a small p and k≤J_p, x_j=1 is a solution and hence the normalized count is ≥p^{−J_p(r−1)}. If k>J_p, let x2,...,xr be arbitrary subject to x_j≡1 modulo p^J_p. Their target for the first summand is congruent to d1 modulo p^J_p. Substitute x1=1+p^{e_p+1}y. The polynomial
    d1 ((1+p^{e_p+1} y)^r−1) / p^{J_p}
has integral coefficients, and reduces modulo p to the linear map d1 (r/p^e_p) y with unit coefficient (all terms of degree≥2 have an extra p). The polynomial has a solution to any target modulo any p^b: inductively, each y modulo p^b can be corrected by h p^b for a unique h modulo p, since its derivative remains a unit. Thus each choice of x2,...,xr has at least one x1. The same normalized lower bound holds for every k.

For p>P0, p does not divide r and at most one d_j vanishes modulo p. Let s=r or r−1 be the number of nonzero coefficients, and z=r−s. For m≠0, the finite-field exponential sum of x↦m x^r is a sum of at most r−1 Gauss sums times multiplicative character values, all with magnitude √p. Indeed the additive sum over nonzero powers can be expanded by the characters of order dividing gcd(r,p−1), and the contribution of the trivial character cancels with x=0. Fourier inversion gives a main count p^(r−1) in N(p). For any a, absolute values directly give normalized error at most (r−1)^s p^(1−s/2). If a is nonzero modulo p, expand the product of the s character sums and sum over the nonzero additive frequency. Each resulting twisted sum is at most √p (the trivial-character sum is −1). This improves the normalized error to (r−1)^s p^(-(s−1)/2).

A solution with any active coordinate nonzero modulo p has a unit partial derivative. At each lift of the modulus the other r−1 digits are arbitrary and the chosen coordinate digit is determined, so each such solution lifts exactly p^((k−1)(r−1)) times to any fixed lift of a. For nonzero a all solutions are of this type. For a divisible by p, at most p^z solutions lack a unit derivative; these reduce the normalized lower bound by at most p^(z−r+1). Thus if s=r the losses across all large good primes are bounded by a summable series, using r≥5 in the unrestricted case and r≥4 for nonzero residues. If s=r−1, the large-prime normalized loss is at most 1/2 by the threshold choice, including the possible nonprimitive subtraction. Each vector has finitely many such primes; the number over the finite family is bounded.

The Chinese remainder theorem and these bounds now give, uniformly for every allowed M and a,
    # { x modulo M : ∑ d_j x_j^r ≡ a } / M^(r−1) ≥ c'_r >0.
For the large good primes the applicable error δ_p is at most C p^(−3/2). By comparison with the integral of t^(−3/2), the sum over p>P0 is at most 2C/√P0≤1/4. Thus the finite product is at least 1−∑δ_p≥3/4, by the elementary product inequality, and one can multiply the finitely many small- and large-bad lower factors.

## 3. Positive integer representations, uniformly for a growing modulus

Put D equal to the largest coefficient in the finite family and choose C_r=r D 2^r. If X≥C_r M^r, each side of the positive box 1≤x_j≤(X/(r d_j))^(1/r) has length at least 2M. Each coordinate residue class occurs there at least (X/(r d_j))^(1/r)/(2M) times. Each simultaneous vector in the box has the required sum bound. Multiplying these counts for every admissible vector yields
    T_r(X;a,M) ≥ [c'_r /(2^r r (∏ d_j)^(1/r))] X/M ≥ [c'_r /(2^r r D)] X/M.
For the chosen coefficient vector x↦(d_j x_j^r)_j is injective on positive integer vectors. This proves the stated lower bound. The modulus range and allowance of arbitrarily many powers of the bad primes are part of the scope.

## Status

This is a written proof using ordinary finite-field Gauss sums and CRT, with no claim of prior-art priority from a limited search. Its point is to identify a barrier to generalizing the cubic proof via normalized ordered-representation counts. It does not settle density of the support or any unbounded representability question, and the complete analytic theorem is not checked in Lean.

The independent control script checks 23,004 exact local coefficient/target counts against the exponent inequalities and 159,300 small-prime normalized lift residues. Lean checks the general prime-power permutation for a linear term perturbed by a prime multiple of a congruence-preserving function, its actual normalized binomial instance, and the product loss inequality. The analytic large-field estimate and CRT/box counting argument are provided in writing, not substantiated by a purported full Lean proof.
