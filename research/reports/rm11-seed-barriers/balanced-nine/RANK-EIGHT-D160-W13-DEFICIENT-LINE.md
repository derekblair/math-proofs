# The deficient nine-site geometry at thirteen corrections

In the thirteen-correction endpoint of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), let S be the 27 spectral sites in the eight-dimensional binary space. The smaller side of any nonconstant cut has at least nine sites. Every ten-site side spans its affine hyperplane. A nine-site side that does not span has affine rank exactly six, and belongs to a unique line of three such cuts. The partition induced by that line has cell sizes (0,9,9,9).

The presence of even one deficient line raises the exact minimum number of size-nine/ten directions from 52 to **60**. In that case at least **21** of those directions have at most one collapsed correction pair. These are necessary conditions, not an endpoint exclusion or a Lean proof. The half-distance cap is still 160.

## Geometry

Write d for the normal of a short side, of size s, and translate within that side so that its affine span is linear. If the side fails to span its hyperplane, choose e in the annihilator of the side's span independent of d. The two cuts e and e+d contain one cell each disjoint from the short side. Each of those cells is an entire side of a cut and must have at least nine sites. Thus 27−s≥18, so only s=9 is possible. The two cells each have size nine.

Let c be the codimension of the short side's span. The same reasoning shows that on the 18-site opposite side, each character of the quotient by that span other than 0 and d has mean zero. On the opposite coset of d, this makes the 18-site pushforward uniform over 2^(c−1) cells by Fourier inversion. Since that power of two divides 18, c≤2 and hence c=2. Each of the three nonzero characters of the two-plane cuts off one occupied cell. Conversely the plane is unique because the annihilator of that side has dimension two. The XOR z of S projects to the missing coset: three cells have odd size and the XOR of all four binary cosets is zero. In particular z is not in S.

Two distinct deficient planes intersect only at zero by uniqueness. Translate by z; their jointly occupied cells form a 3×3 matrix M of nonnegative counts, with each row and column summing to nine. For every entry M_ij there is one mixed direction whose even weight is 18−2M_ij. This follows by adding the two binary linear forms whose zero cells select row i and column j. The minimum side nine gives M_ij≤4, so the row sums also give M_ij≥1. Hence no mixed direction cuts off nine sites. A third deficient plane cannot intersect the sum of the first two except at zero. The replay checks all 55 labelled matrices satisfying these margins and bounds.

## Coupled code distribution

Fix one deficient plane and restrict to its three occupied cells, each of size nine and affine rank six. Each cell has a two-dimensional even affine-relation space on nine labels. Its nonzero vectors have weights in {4,6,8}; enumerate the six possible sorted triples and the corresponding absolute character-imbalance counts on 63 nonconstant forms. For any character modulo the deficient plane, the three absolute imbalances on the cells are odd. Their sum is at most nine, because the four extensions through the plane provide all sign choices up to global sign and every ambient imbalance has magnitude at most nine. There are just seven possible sorted triples of cell imbalances. Each yields a fixed quartet of folded ambient weights.

The certificate combines the three cell marginals with all four weights in each extension quartet and the three nine-site directions of the plane. The [even-code filter](RANK-EIGHT-D160-EVEN-SPECTRAL-SUBCODE.md) leaves 179 possible profiles with z outside S. Of these, exactly 124 pass this additional necessary condition for a deficient line. Their minimum c9+c10 is 60. With 78 original correction pairs, no more than 39 directions can have two or more pairs. This proves the 21-direction guarantee. The 55 rejected profiles could still have only full-rank short sides; they are not eliminated from the entire branch. If z lies in S, all short sides have full rank and the prior independent 21-direction bound also applies.

## Remaining computation

The rank-six scalar test retains cases with eight, ten and twelve local corrections. It checks the half-XOR and affine-flag alternatives separately and does not claim to decide them. The full-rank short-side replay has 74 completed zero rows (5 of 17 size-nine rows and 69 of 130 size-ten rows) under the registered 45-second run; the remaining 73 are not excluded. The raw terminal outputs, manifest and exact audit are included. No end-to-end Lean verification.

```bash
python3 rank-eight-d160-w13-deficient-line.py
python3 exploratory/rank-eight-d160-w13-deficient-nine-scalar.py
mkdir -p /tmp/w13-terminal
tar -xzf w13-terminal-1052.tar.gz -C /tmp/w13-terminal
python3 rank-eight-d160-w13-terminal-audit.py /tmp/w13-terminal
```
