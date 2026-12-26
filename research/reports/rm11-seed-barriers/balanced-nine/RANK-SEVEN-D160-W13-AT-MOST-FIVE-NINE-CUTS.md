# Rank seven has at most five nine-site normals

For the thirteen-correction half-distance-160 endpoint of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), original correction rank seven allows at most **five** nine-site normals. The [previous bound of six](RANK-SEVEN-D160-W13-AT-MOST-SIX-NINE-CUTS.md) leaves the case of exactly six. This closes it by a computer-assisted spectral exclusion. The result is not verified in Lean and neither the thirteen-correction endpoint nor the original conjecture is settled.

## Fiber reduction

Under the earlier correction-normal constraints the systematic relation census yields 249,795 six-normal occurrences. Every occurrence spans dimension four. Use the dual of this span as the quotient x of the 27-point translated spectrum. The other coordinate t lies in a four-dimensional binary space. The six selected weights on the span are 18 and the other nine weights are in {10,12,14,16}. Among 442,246 assignments surviving the total-weight test over the normalized supports, exact inversion gives 5,939 distinct nonnegative integer fiber-size vectors (from 31 supports). Group these under all 20,160 invertible linear maps of the four-dimensional quotient. They occupy 52 orbits. No correction data or weight constraints are strengthened when choosing a representative: linear maps only permute the coordinates of a valid realization.

## Full rows, unsigned and signed

For each nonzero kernel character e and each fiber x, let a_x(e) be the integer sum of that character over the fiber. Every extension of e is outside the span of the six weight-18 normals. Its weight is therefore even and between 10 and 16, which forces the quotient transform of the signed row a(e) to have its 16 entries in {-5,-1,3,7}.

The first search enumerates the allowed signed rows and takes their squares. It assigns square rows across all fifteen e, using the previous Parseval and two-/three-point subspace constraints. In addition, in every fiber it enumerates the literal subsets of the 16 kernel points of the required size. For each partial assignment it requires that some such subset has its entire Fourier-square prefix. Prefix compatibility allows independent translations within each fiber; it does not impose the missing signed constraints. Only five quotient orbits survive, with indices 31, 39, 40, 47 and 52 in the replay.

The second search considers every admissible square assignment in those five orbits (respectively 2, 6, 12, 4 and 2 assignments in the normalized search). At a fixed assignment:
1. Generate every signed row in its square class whose quotient transform has the required palette.
2. List every literal fiber subset with the specified square sequence. One point may be pinned to zero in each of four independent nonempty quotient labels, or in a maximal independent subset if the labels do not span four dimensions. The coordinate shear t → t + Lx sends a chosen point in each of those fibers to zero, permutes the quotient extensions of every e, and preserves all squares. It fixes the zero column as well.
3. Assign whole fiber subsets. In every e table, retain exactly the signed tuples compatible with the assigned subsets. Reject if a remaining fiber has no subset compatible with even the single-coordinate projections of these tables. Branching on all surviving choices in the smallest remaining fiber domain is exhaustive. After a complete assignment, the constraints would hold simultaneously.

The second search finds no lift in any of the five orbits.

## Replay

Decode [the adjacent base64 gzip bundle](w13-rank7-six-normals-excluded-1402.tar.gz.b64), unpack and run `bash replay.sh` with C++20 and Python 3. It starts from the systematic correction-matroid census, reconstructs all fiber profiles and tests both stages. It also checks 160 positive controls for the square-prefix search and 80 literal-fiber positive controls for the signed-lift machinery under a wider palette. The exclusion invokes neither a numerical optimizer nor a published code dataset.
