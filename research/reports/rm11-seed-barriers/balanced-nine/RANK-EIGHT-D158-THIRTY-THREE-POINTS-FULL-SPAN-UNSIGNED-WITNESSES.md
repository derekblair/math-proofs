# Unsigned full-span examples show where the signing matters

This concerns the 33-point, minimum-cut-twelve,
weight-136, rank-eight, half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
After [excluding minimum span seven](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-EXCLUSION.md),
the full eight-dimensional minimum span is not obstructed
by the unsigned conditions alone, even with ambient
quadratic digit zero. These are witness supports, not
Boolean functions solving the original problem.

Choose a minimum cut and identify its shorter
12-site slice and opposite 21-site slice with a
seven-dimensional space. A zero ambient digit forces
the short slice to have XOR zero, by subtracting the
two cuts along each pair of lifted directions. The
80-class short-side intake and the magnitude-eight
bound leave eight shapes. On those shapes the
opposite Walsh values are 1 where the absolute short
value is 8, either -3 or 5 where it is 4, and one
of -7, 1, 9 where it is zero.

Search the opposite slice among binary indicators,
using those exact Walsh menus and Parseval energy.
For each of the eight shapes the solver found one
normalized origin-included and one origin-absent
support. An independent integer checker confirms all
16 have 33 distinct points, zero XOR, full unsigned
Walsh palette contained in {-7,1,9} off zero, and
eight independent directions at Walsh value 9.
The two origin cases have, respectively, 54 and 42
minimum directions. One unsigned witness is checked
in [Lean 4.34.1](FullSpanEightUnsigned.lean) by kernel
reduction with only propext reported.

As a distinct test, for each of the 16 supports fix
the signs on nine affine-independent sites. There
remain exactly 2^24 sign representatives, since the
global sign and affine character action each preserve
the number of Walsh zeros modulo three. The exact
enumerator finds no signing with the required ten
zeros on any of these supports. This does not classify
other unsigned supports and does not exclude the
full-span branch. The numeric optimization was used
only to propose unsigned witnesses; all reported
properties and the signing tests are exact.

See the [terminal log](w136-rank8-zero-ambient-witnesses-1338-terminal.log)
and [replay archive](w136-rank8-zero-ambient-witnesses-1338.tar.gz.b64).
