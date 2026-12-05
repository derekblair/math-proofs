# A 35-point spectrum has a cut of size at most thirteen

In fact, every set of 35 distinct points of affine rank eight over the binary field has a nonconstant affine cut with smaller side at most thirteen. This excludes all cuts of minimum size fourteen or more from the 35-point, distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). This is a written reduction and a small exact certificate census, not Lean verification or a solution of the original conjecture.

The unsigned Walsh coefficients of the 35-point indicator have sum of squares 256·35, with coefficient 35 at zero. If every nonconstant affine cut has smaller side at least fifteen, the other 255 coefficients have magnitude at most five. But 35²+255·25<256·35. So a putative counterexample has minimum cut exactly fourteen.

Choose such a cut, and identify its parallel affine halves with the same seven-dimensional tangent space. Let U(y) and V(y) be the unsigned Walsh coefficients of their 14- and 21-point indicators. The two ambient lifts of nonzero tangent direction y have coefficients U(y)+V(y) and U(y)−V(y). Therefore
`|U(y)|+|V(y)| <= 7`.
Since V(y) is odd, |U(y)|≤6. This also proves full affine rank seven on the short side, since a nonzero direction constant on that side would have |U|=14.

The short affine evaluation code is binary [14,8], contains the all-ones word, and has minimum distance at least four: the allowed tangent Walsh magnitudes are at most six. Its dual relation code has dimension six, even weights, and no word of weight two. The primal minimum distance condition is equivalent to the dual generator columns being nonzero, pairwise distinct, and having no zero sum of three distinct columns. The [exact unsigned relation catalogue already regenerated for the 37-point branch](RANK-EIGHT-D158-THIRTY-SEVEN-POINT-FINAL-EXCLUSION.md) has 839 classes before these last three restrictions and just **five** after them. The weight function determines the generator column multiset by Walsh inversion, so the exact relation isometry representatives cover all short point sets up to affine equivalence.

For each of those five short shapes, define H as the set of tangent directions where |U|=6. Then |V|=1 on H. Translate the opposite set by the XOR of its 21 points; since 21 is odd the translated XOR is zero. This leaves |V| unchanged and makes every linear evaluation weight e(y) on the opposite set even. On H, e(y) must then be 10, not 11. Consequently the quadratic
`q(y) = binom(e(y),2) mod 2`
is one on H, and q(0)=0. The quadratic formula follows by summing all products of pairs of the 21 linear coordinate evaluations.

The five short shapes have 34, 26, 34, 34, and 22 forced directions respectively. In each, the [explicit certificate](w136-d158-m35-top14-quadratic-0435.log) selects an odd number of distinct forced directions such that every one of the seven linear and 21 quadratic square-free monomials sums to zero modulo two. Therefore every quadratic vanishing at zero sums to zero on the selected directions, contrary to q=1 there. The certificate lengths are 7, 11, 15, 7, and 11. This excludes all five cases without considering spectral signs or the correction budget.

Decode and extract the [exact source bundle](w136-d158-m35-top14-quadratic-0435.tar.gz.b64), then run `bash replay.sh` with Bash, Python 3 and C++20 to regenerate the unsigned relation classes and check the five dependencies. Cuts of minimum size ten through thirteen at 35 points are not excluded by this result.

## The bound is sharp for distinct columns

Delete points 1 and 63 from the [37-point witness](RANK-EIGHT-D158-THIRTY-SEVEN-POINTS-MINIMUM-AT-MOST-FOURTEEN.md). This gives the following 35 points, written as eight-bit integers:

```
5 9 11 16 28 35 39 40 45 56 59 67 76 78 93 105 108 109
114 130 137 143 146 152 155 164 172 193 198 203 212 241 243 244 253
```

The [direct witness check](w136-d158-m35-min13-sharp-witness-0443.py) evaluates all 512 affine forms. There is one evaluation of weight zero and one of weight 35; for the complementary weight pairs 13/22, 14/21, 15/20, 16/19 and 17/18 the counts per weight are respectively 38, 58, 48, 63 and 48. In particular the evaluation map has full rank nine and the minimum cut is thirteen. Hence the exact maximum for projective binary self-complementary [35,9] codes is thirteen. The general binary code table with no all-ones or projectivity requirements is a different problem. This witnesses an unsigned point set, not an eligible signed spectrum of the balanced-function problem. No priority claim is made.
