# The digit does not vanish on a seven-dimensional minimum span

In the 33-site, minimum-cut-twelve branch of the weight-136,
rank-eight, half-distance-158 reduction for
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the quadratic digit cannot vanish on a seven-dimensional span U
of minimum directions. Hence its restriction to U has positive
polar rank: a linear restriction vanishing at the spanning
minimum directions would be zero. This is an exact external
replay with written reductions, not an end-to-end Lean result.
Positive restricted polar ranks and the dimension-eight case
remain open, as does the original conjecture.

The [ambient linear digits](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-LINEAR-AMBIENT-DIGIT.md)
are excluded. If the digit vanishes on U but has positive ambient
polar rank, its exterior cross character is nonzero; translating
the exterior frequency representative removes its constant.
The [exact affine-cubic intake](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-CROSSONE-SMALL-SINGLETONS.md)
already excludes seven and nine singleton cells. It leaves only
the following completion problems, with r the linear span
dimension of the singleton locations A in the projected space:

| Singletons | r | New result |
| -: | -: | --- |
| 11 | 5 | 80 exact projected templates, no Walsh completion |
| 13 | 5 | 76 exact projected templates, no Walsh completion |
| 13 | 6 | 15 fixed smaller sides, no allowable eight-set |
| 15 | 5 | One exact projected template, no Walsh completion |
| 15 | 6 | 20 assembled representatives, no required signing |
| 17 | 6 or 7 | 12 assembled representatives, no required signing |

## Projected rank five and the 13-singleton rank-six case

For rank five, split the doubletons D by the four quotient cells.
The spectrum on the three nonzero quotient frequencies determines
the exact list of possible masses by inversion. The nonzero cells
may be permuted arbitrarily, because GL(2,2) acts as the full
symmetric group on them. Enumerate the sites of the zero cell
outside A, respecting the origin flag. For each other cell form
its complete subset-Walsh menu. At each frequency in A's span
enumerate the four allowed lifts and invert to restrict the three
nonzero cells. The binary join enforces all those local constraints
on the actual spectra, rather than just on separate histograms.
It finds no completion in 12,779,520, 44,826,624 and 921,600 pair
tests for 11, 13 and 15 singletons, respectively.

For 13 singletons of rank six, D has ten sites and the possible
larger quotient-side masses are 6, 8 and 10. The spectrum of that
side has nonzero Walsh magnitudes at most four, by subtracting the
two allowed lifts. A six-site set cannot span the six-space
affinely. A ten-site set would give an affine [10,7,3] evaluation
code. Its three-dimensional dual would need ten distinct nonzero
generator columns, impossible. For an eight-site side use the
[dual eight-set description](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-LINEAR-AMBIENT-DIGIT.md).
Its 28 shortest directions must all lie where the singleton Walsh
value plus twice the smaller-side Walsh value is 1. The prescribed
histogram leaves exactly 15 smaller pairs; an exact independent-axis
clique enumeration visits 480,195 nodes and finds no allowable
eight-site side.

## The remaining signed shapes

At 15 singletons and rank six, D's larger quotient side is again
eight sites, by the six-site rank obstruction. For each of the
nine normalized A supports, the fixed smaller side and required
histogram select a center-row mask containing all 28 short
directions. There are 2,048 dual clique rows. Quotient the larger
side by translations, which extend to linear shears fixing the
other side. For the singleton labels, quotient first by affine
characters and verified linear maps centered at the lone
smaller-side doubleton. Then use only the stabilizers of that
label class to quotient bigger-side supports. These maps act on
the actual eight-dimensional configuration. This leaves 20
representatives for signing.

At 17 singletons the rank-six projection has one singleton shape
and the eight doubletons all in the opposite quotient slice.
The rank-seven projection has a unique singleton direction with
Walsh value -15, separating the zero singleton from the other
sixteen. As in the linear-digit reduction, all eight doubletons
must be on the zero side of that split. Check every translation
avoiding zero, keeping the origin singleton fixed. The two
geometries give 3,072 dual clique rows in total. The exact
phase-preserving stabilizer actions leave nine representatives
on the rank-six geometry and three on the rank-seven geometry.

For each of the 32 actual supports, affine signs fix nine
independent coordinates, leaving 2^24 sign classes. Two
implementations use different affine bases and different residue
representations and reproduce the same full histograms.
The required ten signed Walsh zeros modulo three never occur in
**536,870,912 exact sign tests**. The minima observed are 28, 31,
34 or 37. This resolves the cross-one case, not the other positive
polar rank cases.

Decode and extract the [source archive](w136-m33-min12-rank7-crossone-final-1006-part-00.b64)
(gzip SHA-256 `48995067933e3e16f9ab93deccd5331b10918df002bf40054c205a4de91ae83e`).
Run `bash replay.sh` with Python 3, NumPy and C++20 for the
[terminal](w136-m33-min12-rank7-crossone-final-1006-terminal.log).
Passing a copy of the linked original cubic data also regenerates
the normalized intake. No priority claim is made.
