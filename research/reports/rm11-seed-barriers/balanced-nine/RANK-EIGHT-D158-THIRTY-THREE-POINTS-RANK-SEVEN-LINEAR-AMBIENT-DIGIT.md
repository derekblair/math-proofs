# The ambient digit must have positive polar rank at dimension seven

In the 33-site, minimum-cut-twelve branch of the weight-136,
rank-eight, half-distance-158 reduction for
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
let U be the span of the minimum directions. If dim U=7, the ambient
quadratic digit cannot have polar rank zero. The
[zero digit](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-ZERO-AMBIENT-DIGIT.md)
was excluded by unsigned conditions. The nonzero linear digit does
admit unsigned supports, but no required signing. These are exact
external replays with a written reduction, not end-to-end Lean,
an exclusion of dimension seven, or a solution of the original problem.

A linear digit is zero on U, because it is zero on each minimum
direction. Thus the only nonzero linear digit is zero on U and one
on its exterior row. In the projection along the annihilator line
of U, write A for singleton sites and D for doubletons. X has
values ±1 on A and zero off A; its Walsh spectrum is the exterior
row in {-3,5}. The Boolean sign h=(W_ext−1)/4 has Fourier
coefficients (X−delta_0)/4. Interpolation of the squares of the two
allowed levels gives |A|=15+2X(0). The exact projected first and
second moments leave

| Origin in support | Zero-cell occupancy | Singletons | Minimum count | W=1 in U |
| -: | -: | -: | -: | -: |
| 0 | 0 | 15 | 34 | 39 |
| 0 | 1 | 13 | 42 | 39 |
| 1 | 1 | 17 | 38 | 47 |
| 1 | 2 | 15 | 46 | 47 |

The 13-singleton profile was [already excluded](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-ZERO-AMBIENT-DIGIT.md).
For the 15- and 17-singleton profiles, h has precisely 16 nonzero
Fourier coefficients, all of magnitude 1/4. It has Boolean degree
at most three by the affine four-cube parity argument in that report.
The intake uses the 179 affine coset representatives from the
[published classification](https://eprint.iacr.org/2004/248.pdf#page=20)
and the [independent data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat).
It transforms the representatives and tests every possible Fourier
shift of the distinguished zero coefficient. A translation of h's
argument multiplies coefficients by a character, which is absorbed
by a linear change of the inner bit; a global sign is handled
explicitly. Thus the generated signed singleton tables cover each
possible h. Since the projected digit is zero, the XOR of A is
zero, and the binary matrix of its site coordinates has zero Gram
matrix. Indeed the mod-four cut counts are zero, and doubletons
contribute only linear terms to the second digit.

## A shared eight-point completion

Whenever an eight-site set in the six-dimensional quotient slice
has all nonzero Walsh magnitudes at most four, its affine rank is
six, and its affine evaluation code has dimension seven and minimum
weight at least two. The unique nonzero relation must have support
all eight, or the code would contain a weight-one word. Therefore
the evaluation code consists of the even eight-bit words. Up to
affine equivalence there is one support, with sites
0, the six basis vectors, and their sum.

The directions of Walsh magnitude four correspond to the 28
weight-two words, with their complements identified. Their dual
representation is the 28 pairwise sums of
`{0,u1,...,u6,u1+...+u6}`, where u1 through u6 are independent.
The auditable clique enumeration requires each of the 28 directions
to be allowed, chooses the increasing six independent generators,
and tests the forced last point. Every such eight-point set has
a representation in this enumeration. The physical sites are
recovered by the transpose-inverse of the dual basis. Normalizing
translations is exact; if translations cannot be absorbed by a
global shear, all distinct translations are later restored.

## Fifteen singletons

Here |D|=9 and X(0)=0. On the nonzero annihilator characters of A,
W_A=15, so W_D is -7 or -3 (the formal option -11 exceeds |D|).
If rank A≤4, summing these Walsh coefficients over the annihilator
gives a negative cell occupancy. Rank five forces quotient masses
(0,3,3,3). The exact 20 signed-support shadows, ignoring signs
that do not affect the projected sum, give 16 nonempty shelves,
14,745,600 pairs and zero completions.

At rank six the two D masses are (1,8) or (3,6). In the larger
slice's spectrum, subtracting the two lifts leaves only
{-4,-2,0,2,4} off zero. A six-site set cannot span that slice
affinely, so it is impossible. For the eight-site set apply the
preceding dual description. If p is the single site of D in the
A slice, the 28 shortest directions must lie where
W_A+2 chi_p=1. All other nonzero projected frequencies must have
W_A+2 chi_p in {-7,1,9}, and the a,v histogram gives the exact
counts of these center values. The 24 A,p profiles yield 13,312
dual clique rows and 1,664 translation classes. A translation of
the other slice extends to a linear shear of the ambient support,
fixing A and p. For each signed singleton table, enumerate the
linear maps after centering at p, and use only those whose effect
on the singleton inner labels is an affine character. These maps
and the slice translations give 32 explicit case representatives.

## Seventeen singletons

Here |D|=8 and X(0)=1. The same annihilator average rules out
rank A≤5, since W_A=17 and W_D≤-4 off zero in that annihilator.
At rank six the two slice masses of D are (0,8) or (2,6); six is
impossible by the affine rank argument. In the first case the
shortest 28 directions of the eight-set must lie where W_A=1.
Every other nonzero tangent W_A must be in {-7,1,9}. This leaves
one singleton support and two inner-label classes modulo character.

At rank seven the cubic intake finds a unique direction where
W_A=-15. It separates the origin from the other 16 singleton
sites. At this direction the projected bound forces the split of
D to be (8,0) or (6,2), with the larger slice containing the
origin's projection. Adding each pair of lifted Walsh values
bounds this larger slice's Walsh magnitudes by four off zero:
the A contribution is twice the origin's contribution. Six again
cannot span. All eight doubletons are therefore on the origin's
side, and must avoid the origin itself. If B is the projection of
the 16 far singletons, its nontrivial Walsh values must be in
{-8,0,8}, with the 28 shortest directions of D occurring only at
Walsh zeros of B. This leaves one signed singleton geometry modulo
character. Restore every translation of D avoiding zero, then use
only exact affine maps of the B slice whose linear parts on the
origin side preserve D up to the computed orbits. The two
rank-six phases and two rank-seven orbits give four representatives.

## Signing and replay

For every actual support, multiplying by affine sign characters
fixes nine independent signs and leaves 2^24 normalized signings.
A correction is a signed Walsh zero modulo three, and exactly ten
are required. Two exact implementations using different normalization
bases agree on all 36 full histograms. The 15-singleton
[terminal](w136-m33-min12-rank7-linear-s15-0956-terminal.log) has
minimum 28 in every case. The 17-singleton
[terminal](w136-m33-min12-rank7-linear-s17-0956-terminal.log) has
minima 25 or 28. **None of the 603,979,776 tests has ten zeros.**
The unsigned configurations in the archive are not Boolean-function
solutions.

Decode and extract the separate [15-singleton](w136-m33-min12-rank7-linear-s15-0956.tar.gz.b64)
and [17-singleton](w136-m33-min12-rank7-linear-s17-0956.tar.gz.b64)
archives. Run `bash replay.sh` with Bash, Python 3, NumPy and
a C++20 compiler. To also regenerate the cubic intake from the
published inputs, pass the local copy of the linked data file as
the first argument. Both fresh source trees reproduced the exact
terminal results, including regeneration of the cubic tables.
