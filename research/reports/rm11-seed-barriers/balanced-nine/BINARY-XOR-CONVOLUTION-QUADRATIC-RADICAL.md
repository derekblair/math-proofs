# Solving a singular binary XOR-convolution system by splitting quadratic pairs

**Claim.** Let \(N=2^m\). Given binary arrays \(s,r\) on \(\mathbb F_2^m\), decide \(s*u=r\) over \(\mathbb F_2\) and return a preimage if one exists. Suppose the constant and linear parts of \(s\) vanish in the square-zero basis, and the alternating matrix of its quadratic part has rank \(m-d\). For bounded \(d\), the algorithm below uses \(O(N\log^2 N)\) binary field operations, including basis conversion. It handles arbitrary higher-degree terms, not just quadratic input. This comparison is with dense elimination; a literature check is still needed before claiming priority or improvement over the best specialized method. The application to the balanced-nine sign problem is a relaxation because it does not impose a spatial support restriction on \(u\).

The XOR group algebra is the square-zero polynomial algebra \(A=\mathbb F_2[x_1,\ldots,x_m]/(x_1^2,\ldots,x_m^2)\), using \(x_i=1+e_i\) where \(e_i\) denotes the group basis element in direction \(i\). A subset zeta transform converts between bases. Every zero-constant element has square zero; every unit squares to one.

## One exact split

If the \(xy\) quadratic coefficient is one, write
\[
s=xy\,a+x b+y c+d_0
\]
in the other variables. Here \(a\) has constant coefficient one. The exact coordinate change \(X=xa+c,\ Y=y+ba\) is invertible by substitution; it preserves square-zero relations and fixes the other variables. Direct multiplication gives
\[
s=XY+d_1,\qquad d_1=d_0+bca.
\]
The quadratic part of \(d_1\) is the alternating Schur complement of the \(xy\) block. In particular its rank is two less: in degree one the basis change is invertible, and in degree two the product term is exactly \(XY\). Splitting until no quadratic term remains leaves \(d\) residual variables and a polynomial of degree at least three, hence zero when \(d\le2\).

For any target, first reject \(sr\ne0\) since \(s^2=0\). In the current pair coordinates write the target as \(r_{00}+Xr_{10}+Yr_{01}+XYr_{11}\). The kernel condition gives \(r_{00}=d_1r_{11}\), \(d_1r_{10}=d_1r_{01}=0\). Recursively solve \(d_1u_{10}=r_{10}\) and \(d_1u_{01}=r_{01}\). These two equations are necessary for any solution. If both succeed, then \(r_{11}+Xu_{10}+Yu_{01}\) is an explicit preimage. Convert it back by the inverse coordinate substitution. At the residual \(d\)-variable base, solve directly by elimination; when the residual polynomial is zero a nonzero target fails immediately. Zero initial and zero residual targets are handled by the same rules.

An additional check is the rank formula. Set \(p=(m-d)/2\). Multiplication by the normalized polynomial is a square-zero differential. Each quadratic pair has homology spanned by its two singleton monomials, and its \(\{1,XY\}\) block is contractible even after adding the residual differential. Its full homology dimension is \(2^p(2^d-2\operatorname{rank}m_{d_1^{\mathrm{last}}})\); subtract from \(N\) and divide by two for the rank. For \(m=7,d=1\), the rank is 56.

## Cost and evidence

A multiplication on \(k\) variables uses \(O(k^2 2^k)\) binary field operations by [ranked subset convolution](https://arxiv.org/abs/cs/0611101), the product in this algebra. Each split and inverse substitution uses a constant number of these products. At depth \(j\), at most \(2^j\) targets remain, each with \(m-2j\) variables. The sum of multiplication work is bounded by a constant times \(Nm^2\sum_j2^{-j}\). The initial basis change and kernel test fit the same bound. One residual elimination costs \(O(2^{3d})\); reusing it for each of at most \(2^p\) leaf targets adds \(O(2^{p+2d})\). No general fast bound is asserted when the radical dimension is unbounded.

[Reference implementation](group_ring_image.py) uses ranked subset products and returns a preimage. Its independent sparse-product controls check 200 products, 2,464 image queries and reconstructed preimages when feasible, and 224 exact rank comparisons. The algebra and cost are a written proof, not yet a Lean theorem. In the previously published 40-site fixture, the quadratic rank is six and this unrestricted solver accepts; only the stricter support-restricted joint parity test rejects. No original open conjecture was solved here.

### Word-RAM refinement

On a word RAM with \(\Theta(\log N)\)-bit words and constant-time multiplication of a constant number of words, multiplication on \(k\) variables costs \(O(k2^k)\) word operations: convert both inputs from square-zero to group basis by the binary zeta transform, carry out XOR convolution using the *integer* Walsh transform, then divide by \(2^k\) exactly, reduce modulo two, and convert back. The integer work avoids attempting to invert the Walsh matrix in characteristic two. All intermediate magnitudes are at most \(2^{3k}\), so a constant number of words suffices. Coefficient permutations at a split can use a bit-insertion index formula and a linear array pass.

Substituting this operation in the same geometric recurrence gives \(O(N\log N)\) word operations for bounded radical, while the binary field-operation bound above remains \(O(N\log^2 N)\). These are distinct models, not a timing comparison. The [integer-Walsh implementation](group_ring_image_word.py) matched both independent multiplication methods in the 200 direct tests and passed all 2,464 solving checks and 224 rank checks. The Python bitset representation is a compact reference, not used to claim word-RAM running time empirically.

### Prior-art boundary

[Greuel and Pfister, The Splitting Lemma in any Characteristic, Theorem 3.5](https://arxiv.org/html/2507.17078v2#S3) gives the characteristic-two formal-power-series splitting into quadratic pairs and a higher-order radical part. Its existence statement descends to this square-zero quotient: an origin-preserving automorphism sends each generator square into the square ideal (by the characteristic-two Frobenius map), and its inverse does the same. The square terms then vanish. Thus the *existence of the normal form* is not itself a novelty claim here.

What is analyzed here is an explicit finite pair substitution and preimage reconstruction, with field-operation and word-RAM costs for solving the singular binary XOR-convolution equation with bounded radical. The prior-art check here does not certify that those algorithmic bounds are the first or the best known.
