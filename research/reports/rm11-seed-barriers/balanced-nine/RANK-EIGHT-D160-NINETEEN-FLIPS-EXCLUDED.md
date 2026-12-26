# Nineteen flips are impossible at half-distance 160

This excludes nineteen flips in both remaining profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The odd counts one through seventeen remain at 160. This is an
exact computer-assisted partial result, not Lean verification.

The [local size-four and size-five exclusion](RANK-EIGHT-D160-NINETEEN-FLIP-SIZE4-5-EXCLUSION.md)
also excludes smaller sides. In a 21-point affine evaluation code,
the binary second moment and dual coefficients are inconsistent
if every smaller nonconstant weight is at least eight. Thus some
side has size six or seven.

The signed palette rules out odd local corrections and counts
through ten. For the remaining k=12,14,16,18, the
`w19-high-hulls` replay checks the integer palette, the correction
Parseval moment, and the signed Walsh correlation moment. It covers
the unchanged reference phase, every allowed phase change on a
rank-five or rank-six hull, and the rank-six nonzero-XOR half case.
At k=12 in a rank-five, six-site basis, the
[earlier paired local replay](RANK-EIGHT-D164-FIFTEEN-FLIP-XOR-DIRECTIONS.md)
requires at least four occupied pairs. A rank-three weight-48
small inverse is supported in a hyperplane and requires at least
one paired site. This yields the opposite target tables via
s'=21−s, k'=19−p−k and w'=147−3p−w_small.

## Geometry and sign pins

Outside the small centered support, every opposite centered zero
requires a collapsed pair. The first geometry test considers all
periods of the appropriate dimension and the necessary coset
occupancies, including the two-half zero counts of signed bases.
The second considers candidate small zero cosets with total
opposite-zero cost at most p. A necessary invariant is the complete
histogram of absolute affine hyperplane imbalances of those small
zero cosets, checked against the signed small-shape bank. A branch
that reaches the local search cap is retained, never rejected.

| Opposite size | Full-rank scalar inputs | Basic geometry passes | Refined profile passes |
|--:|--:|--:|--:|
| 14 | 2,055,760 | 18,741 | 10,176 |
| 15 | 4,014,889 | 216 | 0 |

At size 14, each surviving geometry mask sets an upper cap on
occupied opposite pairs. The exact signed inverse test leaves
only these three count/weight/total-pair groups. The geometry
test then uses the opposite centered zeros **and** the unpaired
opposite correction sites. At an unpaired flip both centered
values are nonzero, so this enlarged set still fits in the small
centered support outside at most p collapsed sites.

| k' | w' | p | Rows with pins | Pass augmented geometry |
|--:|--:|--:|--:|--:|
| 4 | 76 | 1 | 265 | 0 |
| 5 | 61 | 0 | 61 | 0 |
| 7 | 61 | 0 | 136 | 0 |

Only one opposite target can have deficient affine rank:
s'=14,k'=6,w'=58,p=1. Rank five would force the centered
weight to be divisible by four. Lower ranks are impossible
by the local six-correction phase or XOR restriction. The
rank-six replay checks 4,098 signed rows with zero and one
occupied paired site, **8,196** keyed rows, all with zero pins.

## Reproduction

The code floor can be checked by importing the exact `solve`
routine in `rank-eight-d160-small-code-shelves.py` and verifying
`solve(21,(8,9,10)) == []`.

Pipe `python3 rank-eight-d160-w19-high-hulls.py` through
`python3 rank-eight-d160-w19-terminal-targets.py /tmp/flip19`
to derive all opposite targets. Generate the small zero-set
bank with `python3 rank-eight-d160-w19-small-zero-patterns.py > /tmp/patterns`.
Compile the referenced C++ sources with C++20 and optimization.

For s'=14,15, pass `s'-8 7 /tmp/flip19/opp{s'}.targets`
to `rank-eight-d160-opp-target-shapes.cpp`, then pass its
rows and `s'-8 /tmp/flip19/opp{s'}.geo.targets` to
`rank-eight-d160-opp-zero-basis-r6-geometry.cpp`. Strip the
weight and mask columns from its positive rows and use
`rank-eight-d160-w19-opp-zero-profile-geometry.cpp` with
the same arguments and `/tmp/patterns`.

Pipe the refined output into
`python3 rank-eight-d160-w19-profile-pin-inputs.py /tmp/flip19 14`.
Run the pin checker from the twenty-three flip proof with
argument 6 and each generated cap file. For each of the three
positive groups, apply `rank-eight-d160-w19-opp14-augmented-pins.cpp`
to its positive-pin rows; its arguments are
`6 capfile small_rank small_weight p /tmp/patterns`.
The small values are (5,68) for k'=4,w'=76, and (6,86)
for the two w'=61 groups.

For the deficient case, run
`rank-eight-d160-w19-deficient14-shapes.cpp` as `6 14`,
restrict to weight 58, and pass each row to the earlier
`rank-eight-d162-w8-deficient-means.cpp` with arguments
`14 1 0 row...` and `14 1 1 row...`. Only the sign pins
are used in this test.
