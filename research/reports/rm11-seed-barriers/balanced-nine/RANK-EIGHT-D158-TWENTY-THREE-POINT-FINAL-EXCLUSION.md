# Distance 158 is impossible in the 23-point weight-136 rank-eight branch

This excludes the entire 23-point spectrum at half-distance 158 within the weight-136, rank-eight residue of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). The earlier minimum-cut exclusions and [unique-cut theorem](RANK-EIGHT-D158-TWENTY-THREE-POINT-SEVEN-CUTS-FORCE-BALANCED-OPPOSITE-COSETS.md) reduce any candidate to a single seven-point cut of affine rank four and centered weight 56, with two opposite points at each of eight quotient positions. The contradiction below uses only the resulting unsigned geometry. It does not require completing the slower signed opposite-mean search.

## The eight pair differences form an affine hyperplane

Let V be the four-dimensional short direction space. Denote each opposite pair by u(x), u(x)+d(x), in the V-coset labelled by x in the three-dimensional quotient. Every d(x) is nonzero. The two signed short charts have the same underlying affine configuration. More explicitly, the replay checks all 25 possible normalized signed charts admit an affine map of the underlying seven points to the set 0,1,2,4,8,7,15 in binary coordinates.

For a nonzero form l on V, let s(l) be its smaller short count. Let n(l) be the number of d(x) annihilated by l. A ternary row on the quotient consists of zero on the split pairs and a sign on the unsplit pairs. Its unnormalized Walsh transform gives the opposite cut weights: the smaller opposite side has weight eight minus the transform magnitude. Since the only size-seven cut is the chosen one, every such magnitude is at most s(l), where s(l) is two or three. The exact ternary-row table gives n(l) in {0,1,2,4} for s(l)=2, and in {0,1,2,3,4,5} for s(l)=3. There are six forms of the first type and nine of the second.

Enumerate the multisets of eight nonzero vectors in the four-cube and apply these fifteen count tests. Exactly 15 multisets pass. The replay verifies they are exactly the 15 affine hyperplanes not containing zero, each with all eight points occurring once. This test does not use an extra signed-profile restriction. As a separate consistency check, the 15 patterns give only two possible unsigned weight histograms and reduce the previously retained signed profiles from 484 to 66.

## Affine pair assignment would realize an impossible quadratic

Write this hyperplane as l₀(d)=1 and set W=ker l₀. Choose the endpoint u(x) of every pair with l₀(u(x))=0, using fixed linear coordinates on the opposite hyperplane. Write d(x)=d₀+g(x) with l₀(d₀)=1, so g is a bijection from the quotient cube to W.

For each nonzero form a on W, take its two extensions to V. Their unsplit supports are the two sets a(g(x))=0 and a(g(x))=1, each of size four. The associated ternary rows, with entries (−1)^(a(u(x))) on their supports, have Walsh magnitude at most three by uniqueness and at most two by even parity. Parseval forces every magnitude to be two. Each support must be an affine plane: a nonplanar set of four has a difference occurring in exactly one unordered pair, which gives a nonzero autocorrelation, whereas the constant Walsh square gives zero autocorrelation at every nonzero shift. At frequency zero, the magnitude two also forces an odd number of negative signs on each supporting plane.

Consequently all nonzero components of g are affine, so g is an affine bijection. Use g(x) as the quotient coordinate, which preserves the Walsh bound. For every nonzero a, the odd sign condition on the support a·x=1 reads

`∑_(x : a·x=1) a·u(x) = 1` in F₂.

Its left side is the quadratic form aᵀ M a, with M = ∑ₓ x u(x)ᵀ. Every degree-at-most-two monomial has even sum over the three-dimensional binary cube. But the required value equals one at all seven nonzero a and zero at a=0, giving odd sum. This contradiction excludes the branch.

Decode and extract [the exact replay](w136-m23-d158-complete-0039.tar.gz.b64), then run `bash replay.sh` with Python 3 and C++20. The decisive remaining claims are the affine chart check, ternary support counts, and exact multiset census, followed by the written quadratic contradiction. This is not a Lean certificate. It does not exclude distance 156, larger spectra at distance 158, or the remaining branches of the original problem.
