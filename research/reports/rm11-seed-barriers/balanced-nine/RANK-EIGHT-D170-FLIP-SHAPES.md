# Rank-eight half-distance 170: a quotient screen for the flip set

This narrows, but does not exclude, the new upper endpoint d=170 in
both remaining quadratic rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
Use the notation of [the small-low exclusion](RANK-EIGHT-SMALL-LOW-EXCLUSION.md)
and [the endpoint obstruction](RANK-EIGHT-ENDPOINT-HYPERPLANES.md).

At d=170 there are z=86 deleted points. Consequently m+w=25, and m is
odd and at least 15. The check excludes w=10 outright, and leaves the
following shapes for the others. These are necessary shapes, not
examples solving the original constraints.

| m | w | Remaining shape of F | Size of ternary Fourier support |
|--:|--:|:--|--:|
| 25 | 0 | empty (not screened here) | 0 |
| 23 | 2 | two points | 128 |
| 21 | 4 | affine plane | 64 |
| 19 | 6 | a 3-flat with two points removed | 96 |
| 17 | 8 | affine 3-flat or affine circuit of rank six | 32 or 116 |
| 15 | 10 | none | |

## Quotient obligations

Let T be the support of the unsigned ternary transform H(1_F).
Let E be the support of the ternary spectrum of h. Its affine rank is
eight because w<32. For b≠0, the ternary spectral self-convolution
is −H(1_F)(b), so every b in T except zero needs at least one
unordered pair of distinct points in E summing to b, while a
direction outside T cannot have just one such pair.

For a surjective linear map pi to F2^j, write v_a for the number of
points of E mapping to a. The occupied quotient points must span
affinely, and their counts sum to m. If N_t is the number of E-pairs
whose sum projects to t, then
- N_0 = sum of binomial(v_a,2);
- N_t, t≠0, is sum of v_a v_(a+t) over one representative of
  each pair {a,a+t}.

Write W_t for the number of **nonzero** members of T mapping to t.
Then N_t≥W_t. If a quotient coset pair at t≠0 has sizes 1 and b,
it supplies b distinct sums. At least b−W_t need another pair with
the same actual sum, and at most N_t−b pairs are available outside
that coset pair. Thus also 2b≤N_t+W_t. These are only necessary
conditions. In each hyperplane cut the same conditions specialize
to crossing capacity i(m−i), within capacity binomial(m,2)−i(m−i),
and singleton-side exclusion when there are no required crossings.

## Exact replay

Every w-point set of affine rank r has an affine image containing
0 and e_1,...,e_r in F2^r; enumerate the remaining w−r−1 unordered
points directly. These normalized sets need not be distinct
affine orbits. The support mask of H(1_F) is repeated uniformly
across the translation directions annihilating this F2^r.
The replay counts this mask in every quotient of codimension
one, two, and three, and exhausts nonnegative integer row occupancies
of total m subject to the obligations above. In dimension three
the seven affine hyperplane cuts are checked as well. A failed
quotient is enough to discard the flip shape. Surviving each
individual quotient does not prove joint realizability.

Across 52,629 normalized sets, ten pass the screen: one (w,r)=(2,1),
one (4,2), six (6,3), one (8,3), and one (8,6). The unique
rank-six eight-point normal form is 0 plus the six basis vectors
and their sum, the affine circuit. The one-dimensional filter
already rules out all ten-point shapes (including the 15 with
unsigned Fourier support 88); dimension two rules out the
rank-four eight-point shapes, and dimension three rules out
the rank-five eight-point shapes.

Reproduce with a C++20 compiler:
```sh
c++ -std=c++20 -O3 -Wall -Wextra rank-eight-d170-flip-shapes.cpp -o /tmp/d170-shapes
/tmp/d170-shapes
```
The optimized and undefined-behavior-sanitized replays agree.
Neither complete rank-eight profile is solved; no Lean verification
or priority claim is made.
