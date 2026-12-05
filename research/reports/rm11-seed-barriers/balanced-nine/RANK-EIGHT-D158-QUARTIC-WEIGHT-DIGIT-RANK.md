# The quartic weight digit constrains the quadratic rank

This written argument strengthens the [top-cut restrictions](RANK-EIGHT-D158-LARGE-SPECTRA-TOP-CUT-STRUCTURE.md) on the 41- and 43-point branches of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). It is not a Lean proof or a solution of the original problem.

Let E be any even binary linear code of dimension eight, written in binary generator coordinates. If e is the weight of a word, write q=b₁(e) and p=b₂(e) for the second and third bits of e, starting from the least significant bit. Thus e/2=q+2p modulo four. The following statements also hold if p is replaced by p xor q.

1. If p has no nonzero values, the quadratic q has polar rank at most two.
2. If p has exactly sixteen nonzero values, q has polar rank exactly four.

To see this, lift each binary coordinate bit to the integer-valued multilinear polynomial on the generator cube. Its coefficient in degree j is divisible by 2^(j−1): use (1−prod(1−2xᵢ))/2 for an XOR. All coefficients of the sum of the coordinate polynomials are even, since every value of the sum is even and a multilinear coefficient is an alternating sum of values. Dividing the sum by two leaves coefficients divisible by four in degrees at least four. Thus e/2 modulo four has degree at most three.

Put q in symplectic coordinates, with quadratic terms x₁x₂, x₃x₄, and so on on its nondegenerate part. The mod-four lift of a mod-two sum of Boolean monomials is their integer sum minus twice their pairwise products. In degree four, only two disjoint quadratic terms can contribute. Since the degree-four coefficient of e/2 is zero, the quartic part of p over the binary field is exactly the sum of the products of every two distinct symplectic pairs. Adding q to p does not change it.

When the polar rank of q is 2r with r≥2, this quartic exterior form has contraction rank 2r: contracting a coordinate vector from one pair leaves its partner and one complete different pair, and such terms distinguish the original coordinate vectors. When r≤1 the quartic part is zero. This proves the first claim. For the second, any nonzero Boolean polynomial of degree at most four in eight variables has weight at least sixteen, as in the [preceding proof](RANK-EIGHT-D158-FORTY-THREE-POINTS-MINIMUM-AT-MOST-SEVENTEEN.md). At equality, any translate of its support is equal or disjoint. Indeed a nonzero first difference has degree at most three, hence weight at least 32, which requires disjoint supports. Therefore the support is a coset of its translation stabilizer, an affine four-flat. Its indicator's quartic exterior form is a product of four independent linear forms and has contraction rank four, proving the second claim.

**41 points, minimum cut sixteen.** If the XOR point is in the spectrum, the previous formula leaves either five or at least thirteen minimum cuts. In the five-cut case the third bit vanishes, so the only nonzero even weights are 16, 18 and 24. The zero-coordinate count is one. The first moment and the number of words then give respectively 5, 160 and 90 of these weights. The quadratic q has weight 160, forcing polar rank four, contrary to the first claim. Thus there are **at least thirteen minimum cuts** when the XOR point lies in the spectrum.

**43 points, minimum cut seventeen.** If the XOR point is absent, the previous formula again leaves either five or at least thirteen minimum cuts. In the five-cut case the third bit vanishes, leaving nonzero even weights 18, 24 and 26, with five words of weight 26. The first moment gives 18a + 24(250−a) + 26·5 = 128·43, where a counts words of weight 18. This requires 6a=626, impossible. There are therefore **at least thirteen minimum cuts** when the XOR point is absent.

In either ambient size, the borderline case in which the third bit has weight sixteen also fixes the quadratic rank to exactly four. These restrictions use no assumptions about the spectral signs or the local mean solver.
