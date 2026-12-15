# Batch-dynamic triangle count versus fully sparse products

Exact output after each whole batch, not per edit. All costs here are rational arithmetic, including unit zero tests, plus indexed graph operations; no word-RAM bit-complexity transfer is implicit.

## Benchmark audit

[Abboud, Bringmann, Fischer, Künnemann (ABFK), SODA 2024, arXiv:2309.06317](https://arxiv.org/pdf/2309.06317): Definition 1.5 and Theorems 1.6–1.7 measure input nonzeros and all actual nonzeros in the entire product, not merely requested positions. For r=1 the equation is sigma = omega(sigma-1,2-sigma,2-sigma). At sigma=4/3 the shape is (1/3,2/3,2/3), so the newer dual exponent 1/2 ([Uznański, Corollary 1.2](https://arxiv.org/html/2610.10494v2)) gives 4/3. This substitution uses characteristic-zero arithmetic over Q. ABFK gives deterministic Boolean and Monte Carlo general ring multiplication; do not call their signed algorithm Las Vegas. [Graia, arXiv:2608.18496](https://arxiv.org/html/2608.18496), Theorem 1.1, gives a deterministic exact arbitrary-ring algorithm measuring actual support, including possible cancellation.

ABFK §5.1 Theorem 1.3 is a special-aspect equivalence: X,Z have size n^mu,n, so the entire X×Z product already has at most n^(1+mu)=O(m) positions in that regime. Forward direction computes all two-hop pairs and then filters by the query mask. The reverse direction densifies and inserts every X–Z edge. Their §5.4 counting equivalence is in randomized algorithms for polynomially bounded integer weights and the same special dimensions. None is a reduction from arbitrary queried entries with a possibly dense full product to genuinely output-sparse multiplication.

[Alman–Vassilevska Williams, arXiv:2610.06783](https://arxiv.org/html/2610.06783), Theorems 1/25 and Corollary 26, do compute requested positions, but on short-middle products of bounded integer matrices; the general thin condition is D<=N^epsilon for epsilon<.1204. [Majdoddin, arXiv:2610.17420](https://arxiv.org/html/2610.17420) extends the power range to epsilon<ln(4)/(5 ln(5))≈.17227. These assumptions do not hold in the long-middle Gram branch in general. This audit does not rule out a new reduction to a suitable thin shape.

## Positive exact hybrid with actual support

Let A be the old symmetric zero-diagonal weighted adjacency matrix, B the corresponding new matrix, and D=B-A. Let m bound the old/new edge counts, with at most Delta changed pairs. Define P=AD, actual numerical support (not a mask). Then, by cyclicity of trace, symmetry, and trace(U³)/6 being weighted triangle count,
    count(B)-count(A) = (dot(A,P)+dot(D,P))/2 + count(D).
Only one mixed product P is needed: dot(A,P)=tr(A²D), dot(D,P)=tr(AD²), where dot is entrywise inner product. A signed static sparse triangle count for D is O(Delta^(18/13+epsilon)) via the ordinary AYZ low/high split and the 9/4 square arithmetic bound. It does not materialize D². The contractions can iterate P and look up A,D.

Suppose a bound nnz(P)=O(m^r) is promised for a fixed r in [0,2]. A deterministic exact implementation from Graia Theorem 1.1 has, with the newer rectangular backend, the explicit upper exponent
    S(r)=max(1+r/3, 5/6+r/2, r).
Thus the overall exponent is max(S(r), (18/13)log_m Delta) up to arbitrarily small slack and the linear input cost. A structural promise on nnz(|A||D|) is sufficient, but not necessary. Cancellations are allowed if the actual signed product has the promised size. This is a promise-based theorem, not a claim that safely detecting the promise, or retaining multiple expensive state structures across arbitrary batches, is free.

Justification of Graia's exponent with no Monte Carlo transfer: use Graia's compact dimension parameter n=Theta(m), sparsity exponent 1, and output exponent r. For each a+b=r in his beta_Q(1,r) maximization, set s=S(r). Consider an n^a×n by n×n^b product, at most O(n) nonzeros in each input. If min(a,b)<s-1, enumerate all two-paths in O(n^s) by bounding the shorter outer side. Otherwise split the middle by degree in the first factor: middle-degree at most n^(s-1) gives O(n^s) two-paths by charging the other factor; above threshold there are O(n^(2-s)) middle indices. The remaining exponent is at most omega(a,2-s,b). Convexity and symmetry in the outer pair bound this by the endpoint shape omega(s-1,2-s,1+r-s).

For 0<=r<=1, s=1+r/3, and the endpoint dimensions sorted largest first are (1-r/3,2r/3,r/3). The short dimension satisfies c<=ab/(a+b) in Uznański's Theorem 1.1, so the exponent is the sum of the two longest, 1+r/3. For 1<=r<=5/3, s=5/6+r/2; the endpoint shape interpolates linearly between the r=1 dimensions and the r=5/3 dimensions (2/3,1/3,1), whose upper exponent is 5/3 by the same criterion. Convexity gives s throughout. For 5/3<=r<=2, s=r, and the sorted endpoint (1,r-1,2-r) obeys c<=ab/(a+b) since r²-r-1>=0. Thus the maximization of required sparse-rectangular products is bounded by s everywhere. The r=0 case, if wanted separately, also follows by inserting any arbitrarily small positive r and absorbing its power in the epsilon slack. A sharpened upper curve is possible by directly solving with the exact rectangular bound rather than interpolating; no lower bound is asserted.

For Delta=m^.9 and promised linear P support this gives exponent 4/3, smaller than the earlier general batch-work exponent 1.33962638. For smaller actual support r<1, it gives 1+r/3 unless the D-only term dominates. This is a genuine restricted arithmetic upper bound but does not imply a uniformly stronger public competitor.

## A noncancellative counterfamily to the direct all-rotation substitution

Let m0=q^10 and t=q^9 for integer q>=2. A tripartite instance has disjoint local blocks, with old edges only U–K and K–V and all inserted edges W only U–V. Write A0 for U×K, B0 for K×V, W0 for U×V. All weights are 1. Add:

1. One K center joined to all t U vertices and t V vertices, plus t marked matching edges U–V. Here A0 B0 has t² nonzero entries.
2. One U center joined to m0 K vertices, with one K–V attachment per K vertex and attachments distributed surjectively across t V vertices; insert the t U-center–V spokes. Here A0^T W0 has m0 t nonzero entries.
3. Mirror block 2 swapping U of the previous block with V and vice versa. Here W0 B0^T has m0 t nonzero entries.

The old host has 4m0+2t edges and the batch inserts 3t edges, hence Delta=Theta(m^.9). Every old or marked edge is part of a triangle with a mark, so deleting edges that never participate doesn't explain away the blowup. There are no cancellations: all products in the displayed orientations have support sizes at least m^1.8 or m^1.9. In the absolute adjacency split, nnz(AD) is at least m0 t, and nnz(A²), nnz(D²) are at least t² (a shared-neighbor block of A and a marked-star block of D respectively). Fully materializing an entire rotation therefore already exceeds m^(4/3), regardless of the FSMM backend. These are explicit output-size lower bounds on the three direct strategies, not on arbitrary algorithms. The gadgets split easily, so a structural hybrid may handle this family efficiently; that does not establish a uniform support cap after sophisticated preprocessing.

## Reproduction

Run python3 replay.py: 2,000 exact signed before/after identity checks against literal triangle enumeration, five explicit all-rotations support/participation checks, and exact rational endpoint shape checks. The reference multiplies sparse lists directly for validation and does not instantiate Graia's or Uznański's fast algorithms. No Lean verification or priority claim is made.
