# Restricted polar rank two excludes nineteen singletons

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional minimum span of restricted polar rank two
cannot have nineteen singleton locations. This excludes that case
for both restricted quadratic weights, 32 and 64. It combines a
written reduction with exact external enumeration. The four
unsigned witnesses below are Lean-checked; the entire signed
exclusion and the original problem are not Lean-verified.

## Balanced restricted digit

All singleton sets have rank seven by the
[maximal-support reduction](RANK-EIGHT-D158-RANK-SEVEN-RESTRICTED-RANK-TWO-MAXIMAL-SUPPORT.md).
For a balanced digit normalize $q=ab+c$. The four $q=0$ blocks,
indexed by the first three coordinates, have total third-digit
weight 60 or 56. The first block contains the origin, where the
third digit is zero. At weight 60 the
[three constant blocks argument](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-BALANCED-SEVENTEEN.md)
applies. At weight 56, if their common cubic part is nonzero, each
block must have weight 14. The two omitted points in each block
have the same difference, since that difference is determined by
the four cubic coefficients of the two-point indicator. The zero
block thus fixes its first omitted point and its quadratic part.
If the common cubic part is zero, then at least two of the other
three blocks are constant one; otherwise the maximum total is
$12+16+12+12=52$. In either case the resulting quadratic relations
can be imposed before enumerating the remaining words.

After the shape and cubic filters there are 2,067 geometric charts
and 1,780 distinct cubic keys. The four-block word enumeration
produces 54,440 chart/word pairs. Of these 5,672 pass the
Gram and global moment bounds; none passes all of the inverse
Fourier marginal bounds.

## Weight-32 restricted digit

Normalize $q=ab$. There are 1,071 charts and 1,069 distinct cubic
keys. From 55,732,610 chart/word pairs, 8,518 pass the augmented
Gram, moment, per-site margin, and quota tests. Checked isomorphisms
of the singleton sets preserving $q$ reduce these to 284
representatives. Exact nonnegative integer multipliers eliminate
282 LP relaxations; the least strict certificate gap is 851.

In the remaining two cases the inverse Fourier margins force the
origin to be a doubleton and restrict the optional doubleton sites
to sets of size 40 and 24. The cut parity on the basis directions
fixes the XOR of all doubleton locations. Enumerating the first
five additional sites in sorted order determines the sixth by XOR.
Exactly two sets pass the full spectral inequalities in each case.
This subdivision uses no optimizer. All four configurations are
witnesses for the **unsigned** constraints, as checked in
[Lean](RankSevenUnsignedNineteenWitnesses.lean) using kernel
reduction and only standard axioms.

## From the unsigned witnesses to a signed obstruction

For each of the two singleton shapes, affine shears along the
annihilator line normalize eight singleton sheet choices. These are
an affine basis because the 19 singleton locations have full
linear span and XOR zero. Translating in the annihilator line
then enforces the ambient XOR-zero normalization, which fixes
the total singleton-sheet parity because there are seven
doubletons. After this normalization there are 2,048 exterior
orientation tests per shape.

The exterior transform must have values in $\{-7,-3,1,5\}$.
Its digit is read off from the two disjoint palettes and must differ
from $q$ by an affine linear function. Exactly four normalized
orientations survive for each shape, giving 16 lifted supports
after including the compatible doubleton sets.

Now apply the [ten-zero signed condition](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-MINIMUM-DIRECTIONS.md).
On each lifted support, quotient the coefficient signs by
affine sign characters, fixing nine independent signs. All
268,435,456 remaining sign choices were tested modulo three.
The minimum number of zeros was 37; none had exactly ten.
The four Lean-verified unsigned witnesses therefore are **not**
counterexamples to the original conjecture.

## Reproduction

Concatenate [part 0](w136-rank7-r2-nineteen-signed-1105-part-00.b64)
and [part 1](w136-rank7-r2-nineteen-signed-1105-part-01.b64),
decode and extract (gzip SHA-256
`665afe6f3b5dc01b68c628c6833a0f48913a46062f53b88121bdc99a36ff839a`).
Run the replay script with the
[public cubic representative data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat).
The [terminal](w136-rank7-r2-nineteen-signed-1105-terminal.log)
contains the explicit doubletons and all 16 signed endpoints.
No numerical optimizer is required by the replay.

Only the 21-singleton case remains at restricted polar rank two.
Other polar ranks and minimum span eight remain open.
