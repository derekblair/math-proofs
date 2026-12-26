# Eleven corrections at half-distance 160 have affine rank at most six

For [Lou–Xu–Wang's balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4), consider the eleven-correction branch at half-distance 160, with its 29-site spectrum on the eight-dimensional binary space. Original correction affine ranks [nine](D160-W11-ORIGINAL-CORRECTION-RANK-NINE-EXCLUDED.md) and [eight](D160-W11-ORIGINAL-CORRECTION-RANK-EIGHT-EXCLUDED.md) were already excluded. Here both possible minimum spectral-cut cases are excluded at rank seven. This is a written reduction and exact replay, not an end-to-end Lean verification. Rank six and lower, the original endpoint, and the open problem are not settled.

## Rank-seven pair geometry and the nine-site chart

Translate the spectral XOR to zero, so all its linear character weights are even. Every nonzero direction has smaller-side size at least nine by the previous [short-side screen](RANK-EIGHT-D160-W11-QUADRATIC-PAIR-SHELF.md), and every nine-side direction requires at least three pairs of original corrections with difference equal to its direction. Thus in the XOR-zero normalization each nine-side direction has even weight 20, while each other nonzero direction has even weight at least 10.

Normalize an affine basis of the eleven original correction points to zero and the seven coordinate vectors, and enumerate the remaining three points. In all 280,840 presentations the maximum pair multiplicity is four. If three or more directions have multiplicity at least three, they are exactly the seven nonzero elements of a three-space, and each has multiplicity three. (Some supports have exactly two directions of multiplicity three; no subspace conclusion is used for those supports.) This is checked explicitly, not inferred just from the multiplicity histogram. Over the seven nonzero forms of that three-space the total spectral weight is at most 4 × 29 = 116, since each individual spectral point contributes zero or four. Five nine-side directions would already force at least 5 × 20 + 2 × 10 = 120. There are therefore at most four nine-side directions.

If the nine-site side had affine rank at most four, choose a three-dimensional space of tangent forms constant on it, in its seven-dimensional hyperplane. On the twenty opposite sites both lifts of any nonzero such form must have smaller-side size at least nine. Hence the opposite-side split is 9/11, 10/10 or 11/9. The eight projected integer cell counts sum to twenty, and their seven nonconstant Walsh coefficients lie in {−2,0,2}. By Parseval, the sum of squared cell counts is at most (400+28)/8, and is even. It is at least 52 by distributing twenty integers as evenly as possible, so it is exactly 52. Thus four of the seven nonconstant coefficients are nonzero. Each yields one further nine-side direction among the two lifts, giving five in total, a contradiction. The nine-site side has rank at least five.

## Exact nine-site exclusion

The nine-side direction carries exactly three or four collapsed pairs. Its full projected correction support has rank at least five, since the projection loses at most two dimensions. Consequently any local subset has at most two even affine relations if the pair count is three and at most one if it is four. The scalar filter enumerates the zero-, one-, and two-dimensional even relation spaces with no relation of weight two. It uses their signed Walsh magnitude quotas and the necessary capacity of the opposite radical half. Signed affine equivalence is checked using the relation columns and the marked sign syndrome.

The scalar filter yields 26,646 presentation/count/parity rows and 33 chart groups. Thirty-two groups have zero opposite budgets in the exact point-and-phase search. The last chart has spectral rank six, three total pairs, eight occupied correction positions, ternary weight 72, and normalized signed extras 15+, 51+. Its centered support has XOR zero. The independent six-dimensional quotient implementation checks its possible affine phase flags, and finds only the constant-one flag. It tests all four counts of *locally occupied* paired positions (zero through three), with total pairs fixed at three and projected rank at least five. The four opposite-budget counts are 13,608, 0, 0, 0; no mean survives. The hard chart is discharged by this quotient replay, not by a generic run that did not terminate.

## Exact no-nine exclusion

In the no-nine case, the existing [anchored spectral profile screen](D160-W11-NO-NINE-SPECTRAL-DIAGNOSTIC.md) leaves profiles with at least three ten-site cuts. In any such cut the ten sites have affine rank seven: otherwise a nonzero tangent form constant on them has a lift with at most nine of the nineteen opposite sites on one side. Enumerate the 27 signed normalized ten-site charts, allowing every total pair count from zero to four and respecting the projected rank floor five and the ambient minimum cut size ten. The terminal results are:

| Total collapsed pairs | Signed chart/count groups | Opposite budgets | Surviving means |
|---:|---:|---:|---:|
| 0 | 94 | 71,260 | 0 |
| 1 | 80 | 70,903 | 0 |
| 2 | 65 | 8,891 | 0 |
| 3 | 51 | 4,094 | 0 |
| 4 | 38 | 99 | 0 |

The pair count in these rows is the original total for the selected direction, not the number seen on one chart. The exact phase/mean checks retain the required rank and signed constraints and do not treat timeouts as evidence.

Decode and unpack the [nine-site replay](w11-rank7-nine-1732.tar.gz.b64) and [no-nine replay](w11-rank7-none9-1730.tar.gz.b64) separately, then run `bash replay.sh` in each directory with Python 3 and C++20. The second replay uses the earlier exact anchored-profile ledger as an explicit dependency; it is not a standalone proof of the earlier spectral reductions.
