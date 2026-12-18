# A multigraph reduction excludes rank-six class 4

Rank-six class 4 of the [25-point eight-cut atlas](RANK-EIGHT-D158-M25-SIGNED-EIGHT-CUT-ATLAS.md)
is excluded. The [previous exact screens](RANK-EIGHT-D158-M25-PROJECTED-CORRECTION-CERTIFICATES.md)
leave this class only at (k,q)=(16,0) or (18,0).
The arithmetic and census below are external to Lean. This is not
a solution of the 25-point branch or the conjecture.

## From corrections to an eight-vertex graph

The centered tangent Walsh array is 26 on eight frequencies P and
−6 elsewhere. The palette forces T(p) to be 8 or 12 for p in P.
Write m for the number of 12s. At the spatial origin the centered
sign is −1, so the projected correction multiplicity there is −n0
with n0∈{0,1,2}. Since q=0 the cross sum gives
`128k = 32(64+4m) + 384n0`, or `k=16+m+3n0`.
For both remaining k this forces n0=0 and m=k−16.

For every other nonzero centered spatial site, its sign-adjusted
character on P disagrees with +1 at exactly two coordinates. The
28 nonzero base sites other than the origin give all 28 distinct
pairs of peak labels. Each base site has two physical lifts.
A projected correction support is thus a multigraph on eight
vertices with edge multiplicities zero, one or two. Vertex
degrees are (k−T(p))/2: all four when k=16, or two threes and six
fives when k=18.

The only affine dependence on the eight peak labels is their full
sum. Therefore each permutation extends to an invertible affine
map on the frequency span, with its corresponding spatial sign
change. It preserves the short centered spectrum and induces the
stated permutation of the pair labels, hence preserves the full
palette, phase rank and pin tests under a lift to seven variables.
We may use the first two vertices for the degree-three positions.
The eight singleton frequencies and the 56 frequencies which are
XORs of three distinct peak labels are distinct and exhaust the
tangent frequency space. For each such odd set, the coefficient
is k minus twice the number of selected multiedges crossing it.
The program enforces the scalar palette for every triple.

## Exact replay

| Corrections | Scalar multigraphs | Projected rank at least four | Orbits | Physical lifts | Palette and full rank six | Signed pins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 336,875 | 318,360 | 25 | 330,496 | 14,656 | 0 |
| 18 | 253,230 | 244,650 | 227 | 5,079,296 | 155,520 | 0 |

The rank filter is necessary because bordering a quadratic polar
matrix by one coordinate increases its rank by at most two.
The orbit groups are S8 and S2×S6 respectively. Every labelled
graph in each orbit is required to be present in the enumerated
bank before being removed. Each single edge is lifted to either
site independently; a double edge uses both sites. The program
checks the full 128-entry signed palette, the full quadratic
rank, and the signed pin at every selected spatial site. Neither
correction count needs an opposite-side test. Replaying the lift
with the maximum, instead of minimum, encoding in every orbit
gives the same terminal counts.

Build both C++ sources with C++20 and `-O3 -mpopcnt`. Run the
first with correction count 16 or 18 and the chart input on
standard input; its standard output is the projected bank. Then
run the lift with that count and the bank filename, again with
the chart on standard input. Its terminal record is on standard
error. The sources regenerate the banks from scratch. This
brings the local atlas to seven excluded classes out of eighteen.
