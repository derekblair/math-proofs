# Restricted polar rank two excludes seventeen singleton cells

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional span of minimum directions with restricted polar rank
two now requires at least nineteen singletons. Earlier reports exclude
[up to fifteen](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-FIFTEEN.md)
and [seventeen with a balanced restricted quadratic digit](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-BALANCED-SEVENTEEN.md).
Here the remaining quadratic has weight 32 and is normalized to
$q(y)=y_1y_2$. The argument is an exact external verification of an unsigned
necessary system, not Lean verification or a solution of the original problem.

## Exact finite reduction

The [full singleton rank argument](RANK-EIGHT-D158-THIRTY-THREE-POINTS-HYPERBOLIC-SINGLETON-FULL-RANK.md)
eliminates singleton spans of dimension at most six. At rank seven the
cubic exterior intake gives 24,994 normalized singleton placements before
the scalar cases are attached. This yields 32,845 pairs of geometry and
scalar data, grouped into 30,672 keys of the form $(v,\text{cubic part})$.
The allowable values of $v$ are 19, 23, and 27.

Let $B$ be the projected cut count with doubletons counted twice.
The third cut digit $K=(B-2q)/4\bmod 2$ is a Boolean cubic. Its cubic
coefficients are the singleton triple parities in the normalized
coordinates. On the three off-quadratic blocks indexed by the
first two coordinates, the weight of $K$ is exactly $95-v$.
Enumerate the common quadratic part on the last five coordinates,
two affine shifts, and the final cross bit. This generates every
compatible cubic without a search through degree four terms.

Joining the generated words to the full-rank charts gives 56,219,924
rows. The augmented Gram constraint leaves 18,427,498; checking
pointwise Walsh ranges and the three global moments leaves 16,091,753.
Per-site inverse Fourier intervals give 2,229,188, and the required
total number of available and forced doubleton sites gives 668,140.

## Solver-independent exclusion

At every nonzero frequency the eight-doubleton Walsh value is either
fixed or can differ by eight between its two allowed choices.
Write the variable choices as $w_y+8h_y$, with $h_y\in\{0,1\}$.
The origin flag and the Walsh energy determine the exact sums
$\sum h_y$ and $\sum w_yh_y$. The inverse transform at each
physical site fixes or bounds the number of high choices in each
character half, using the necessary integrality and the extrema of
the fixed-cardinality sums in those halves.

Checked linear isomorphisms of the singleton geometries, preserving
the two factors of $q$ up to interchange, map 17,411 occurring
geometries to 110 representatives. There are 9,290 distinct mapped
words before quotienting by stabilizers and 574 after. The frequency
word is transported by the transpose of each checked physical map.

For each of the 574 rows the relaxed box $0\le h\le1$ and its remaining
linear inequalities $R h\le b$ are already inconsistent. The supplied
nonnegative integer multiplier vector $a$ obeys

$$
   \sum_j \min(0,(a^{\mathsf T}R)_j)>a^{\mathsf T}b .
$$

Every strict inequality was independently re-evaluated using integer
arithmetic alone. The smallest gap is 430. The verifier does not
invoke an optimizer.

## Reproduction

Concatenate [part 0](w136-m33-min12-rank7-restricted-r2-hyperbolic-seventeen-1053-part-00.b64), [part 1](w136-m33-min12-rank7-restricted-r2-hyperbolic-seventeen-1053-part-01.b64), [part 2](w136-m33-min12-rank7-restricted-r2-hyperbolic-seventeen-1053-part-02.b64), [part 3](w136-m33-min12-rank7-restricted-r2-hyperbolic-seventeen-1053-part-03.b64) in numeric order, decode,
and untar. The archive SHA-256 is
`ba68aa05749069c25bc2e934ca882abd62cbb11f4d67cdd9ec1c824b9b786836`.
Pass the [public cubic representative data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat)
to the replay script. The archive includes shard and representative
hashes and the integer certificates. The [fresh source replay](w136-m33-min12-rank7-restricted-r2-hyperbolic-seventeen-1053-fresh.log) matched all 27 expected hashes and certified all 574 gaps.

The remaining singleton counts for restricted polar rank two are 19 and 21.
This does not exclude other restricted polar ranks or minimum span eight.
