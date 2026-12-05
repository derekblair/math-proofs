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

## Below twice the quartic minimum weight

The [Kasami–Tokura normal-form theorem](https://doi.org/10.1109/TIT.1970.1054545) also excludes third-digit weights 24, 28 and 30 here. In eight variables and degree four, apart from a single product of four linear forms, its low-weight forms are:

- A product of two common factors times a quadratic with two or three symplectic pairs, giving weights 24 or 28.
- A product of one common factor times two products on disjoint triples, giving weight 28.
- A sum of two products on disjoint fours, giving weight 30.

In the first case the quartic exterior form has contraction rank six or eight and a nonzero common linear factor. The divided-square form of a symplectic quadratic of rank at least six cannot have such a factor. For every nonzero linear form ℓ, its wedge with the divided-square is nonzero: inside the active space send ℓ to the first symplectic coordinate and use the product of two other complete pairs; outside the active space use its nonzero outside component. The second case has odd contraction rank seven, which also cannot be a divided-square form. Finally a sum on disjoint fours has a nonzero vector whose contraction is a decomposable three-form. For the divided-square at rank eight, every nonzero vector has a contraction equivalent to one linear factor wedged with the rank-six alternating form on the other three pairs. That three-form has contraction rank seven, not three. Rank eight is necessary here by the contraction rank of the quartic itself.

Consequently a third digit (also when XORed with the second digit) of weight below 32 has weight **zero or sixteen**, and the earlier rank conclusions apply. For the 41-point minimum-sixteen and 43-point minimum-seventeen cases:

- In the case where the moment formula is p=6+2A, there are either exactly five or at least thirteen minimum cuts.
- In the case where it is p=−10+2A, there are either exactly thirteen or at least twenty-one minimum cuts, since the p=0 possibilities were ruled out above.

The smaller count in either line requires polar rank four for the quadratic weight digit.

## A weight congruence

In eight variables the weight of the quartic digit is 2 modulo 4 when q has polar rank eight, and 0 modulo 4 otherwise. This also holds for p xor q. To see it, expand the mod-two sum of the polynomial's monomials as an integer sum modulo four. The individual monomials all contribute counts divisible by sixteen. Among pair products only unions of size eight contribute modulo four, with coefficient −2; all higher products have coefficients divisible by four. Thus the weight modulo four is twice the parity of the complementary pairs of quartic monomials in the leading form.

For rank at most six those monomials use at most six active variables, so there is no complementary pair. For rank eight they are the six products of two of the four symplectic pairs. Exactly three unordered pairs are complementary. In particular the digit cannot have weight 32 at rank eight; together with the low-weight classification above, it must have weight at least 34. In the ambient cases p=6+2A or p=−10+2A, the number A of minimum cuts is therefore even at rank eight and odd at lower rank. This congruence follows directly from the Boolean polynomial, independent of a tabulated weight enumerator.
