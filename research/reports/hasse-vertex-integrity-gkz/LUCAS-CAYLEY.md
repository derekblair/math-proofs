# Selected coefficients of products with large powers

> **Prior-art update:** [Harvey's deformation recurrence](HARVEY-PRIOR-ART.md) gives an unconditional soft-square-root dependence on the prime for bounded-degree powers of exponent O(p). The algorithm described below is an alternative, not the strongest known prime-exponent comparison.
Take fixed, finite nonnegative supports S_i, and let the input polynomials G_i in F_p[x_1,...,x_d] have these supports (zero weights are allowed). The input also specifies the exponents n_i and a multi-index b. They need not fit in a machine word. Write L for the number of radix-p digits of the largest index or exponent in the nonnegative case.

**Claim.** A selected coefficient of the product of the G_i to the powers n_i can be computed in soft-O(L sqrt(p)) bit operations after radix conversion, with constants depending on the supports and a fixed facet certificate window, whenever the finite certificate below passes. Without the certificate the exact one-point backend gives soft-O(L p) under the same fixed-support convention. For signed n_i and unit constant coefficients, the same bounds apply using the digit count of b after reduction of the signed exponents (with the bit cost of reading and reducing those exponents separate). This is selected-coefficient complexity, not the cost of writing the product. The explicit factor list is part of the input; factor discovery is not included.

## One digit is a grouped fibre, not a convolution over p many indices
For one vector of digits m_i in [0,p-1], make the Cayley columns (a,e_i,1), for a in S_i. Use a weight equal to the coefficient of x^a in G_i; keep the explicit group coordinates e_i separate from the common final height. Extract the divided-power fibre at beta=(u,m,sum m). Its exact value is

    Z_beta = sum over Av=beta of product_j (w_j^v_j / v_j!).

Expanding the product by the multinomial theorem gives its requested digit coefficient as Z_beta times the product of the group factorials m_i!, **not** (sum m_i)!. The total height can exceed p. The grouped factorials are all units modulo p, and each original v_j is bounded by its own group digit. This is what makes a single fibre computation sufficient.

In the saturation, every nonzero column has nonnegative integral group coordinates with positive sum, since the final height is their sum, and every original nonzero graded column has height one. This remains true on projecting to independent coordinates: the group values are recovered from the original lattice. For every nonzero term of a perturbed fibre, each saturation exponent v_j is bounded by at least one group digit (pick any positive coordinate). Likewise, on a compressed positive path from 0 to beta, every equal-column block is shorter than p. This distinction makes both the grouped factorial extraction and the sublinear algorithm valid even when the total height is not less than p.

Run the finite symbol-rank certificate of [FACET-TRANSPORT.md](FACET-TRANSPORT.md) on the saturated Cayley support at the actual input weights and the chosen fixed window. Use its facet-prime-size guard. The same positive Euler/facet transport applies to the grouped target. The denominator on each block is a nonzero polynomial modulo p; each physical pole valuation is bounded, and there are at most its fixed degree many roots in the block, which is shorter than p. Use ordered product and monic remainder trees over the bounded-precision residue ring. Multiplying by each m_i! can also be done by a scalar matrix factorial over F_p, or by the same polynomial product/evaluation method, in soft-O(sqrt(p)) bits. The number of blocks and the number/degree of matrix entries are support-dependent constants.

If the guard fails, instead use [ONE-POINT-COEFFICIENTS.md](ONE-POINT-COEFFICIENTS.md). Its single p-divisible perturbation preserves the residue of Z_beta: the preceding grouped argument makes every fibre denominator a p-unit even when artificial columns acquire p-divisible weights. The path has length O(kp), since its integral height increases at each step. Generic forcing and the existing bit-small one-point specialization/balanced exact products give soft-O(p) bit operations for fixed k and fixed supports.

## Arbitrarily long exponents, with a constant carry window
By Frobenius, the whole product is the product over positions j of

    H_j(x^(p^j)),    H_j(x) = product_i G_i(x)^m_ij,

where m_ij are the base-p digits of n_i. Let C_l = sum_i max_{a in S_i} a_l. A contributing exponent u_j in H_j satisfies 0 <= (u_j)_l <= (p-1) C_l. For requested digit r_j of b and incoming carry c_j, the next carry c_{j+1} satisfies

    c_j + u_j = r_j + p c_{j+1}.

Start at c_0=0 and end at c_L=0. Each coordinate of each carry belongs to [0,C_l], by induction and the elementary radix split. Conversely a path gives exactly a decomposition of b, by telescoping; any decomposition yields this path by repeated radix division, since all u_j are nonnegative. Thus a fixed-size transfer matrix at position j has entry

    [x^(r_j + p c' - c)] H_j

from c to c', with negative exponents giving zero. Every entry is one grouped digit coefficient by the preceding section. This does not require finding all coefficients of H_j and does not require the Newton polytope to have a unique interior point.

For signed powers and unit constants g_i, write G_i = g_i U_i with U_i(0)=1. Let p^L exceed every coordinate of b. Then U_i^(p^L) has constant term 1 and all its other monomials have some coordinate at least p^L. It is 1 in the quotient by the ideal generated by x_l^(b_l+1) for all l. Reduce n_i modulo p^L in that quotient and multiply the resulting selected coefficient by the scalar correction g_i^(n_i - (n_i mod p^L)), whose exponent can be reduced modulo p-1. This computes coefficients of rational products involving repeated denominator factors without expanding those factors. Combine identical factors into their exponents before testing the Cayley certificate; the certificate can pass for the base factor even when it fails on an expanded repeated power.

## Scope and checks
The Frobenius/carry identity is standard; see [Dwork congruences](https://arxiv.org/abs/1306.5811) and [higher Hasse–Witt matrices](https://arxiv.org/abs/1605.06440) for related but different congruence formulas for powers of a polynomial. The algorithmic point here is doing a grouped transition by one divided-power fibre with unit *per-group* factorials, preserving the bounded block valuation estimate. The bound is not asserted for growing supports, prime powers, varying support dimension, or for a failed fast certificate. This is a written algorithm and proof, not a priority claim or a Lean proof of asymptotic complexity.

`CayleyCarry.lean` checks the carry bound, ordinary radix split and positive-coordinate block bound. The integer replays use direct multiplication and, for signed cases, multiply the computed Taylor coefficients by the independent literal denominator and compare to the exact numerator. They include grouped total digits at least p, two bivariate factors, an expanded repeated factor that fails certification but works after merging, an exact perturbation fallback, and sparse identities with 100-digit inputs.
