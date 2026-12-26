# An even 27-point spectrum cannot have exactly four weight-18 directions

Let S be 27 distinct points of the eight-dimensional binary space. If each nonzero linear evaluation on S has weight in {10,12,14,16,18}, then there cannot be exactly four directions of weight 18. For [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), this excludes exactly four nine-site cuts at every correction rank in the thirteen-correction half-distance-160 case. Together with the [five-cut exclusion](D160-W13-FIVE-NINE-CUTS-EXCLUDED.md) and the prior rank-seven bound, rank seven has at most three nine-site cuts. This is an exact computer-assisted restriction, not verified in Lean.

Four distinct nonzero directions have rank three or four. In rank three their unique dependence has length three or four; after choosing a basis their types are {1,2,3,4} and {1,2,4,7}. Adjoin any independent fourth basis form to obtain a four-dimensional subspace U. That form and every other nonzero direction of U outside the four specified directions have weights in {10,12,14,16}. In rank four take the independent set {1,2,4,8} as the basis of U. The reduction only uses the spectral assumptions, regardless of the correction set or whether S contains zero.

For each type, invert the evaluations on U to obtain possible fiber sizes. Quotient by the full linear group on the four-dimensional quotient. All residual nonzero characters have their extensions outside U, so all their 16-point transforms are in {-5,-1,3,7}, without the exceptional entry that occurs for five independent directions. Use the [simultaneous Fourier-square prefix and signed-lift tests](RANK-SEVEN-D160-W13-AT-MOST-FIVE-NINE-CUTS.md) with this regular palette at every residual character.

| Span of the four directions | Integral fiber allocations | Quotient orbits | Pass squares | Pass signed lifts |
| --- | ---: | ---: | ---: | ---: |
| Three | 14,472 | 213 | 2 | 0 |
| Four | 16,232 | 883 | 55 | 0 |

The signed stage checks all complete square assignments of the indicated survivors and no actual lifted spectrum exists. The 55 rank-four survivors have 2,397 complete square assignments in that stage; the two rank-three survivors have 101.

Decode [the adjacent gzip bundle](w13-four-normals-and-ten-leverage-1432.tar.gz.b64), unpack it, and run `bash replay.sh` using C++20 and Python 3. It regenerates all fiber-size lists, reconstructs the candidate signed-row inventories, and checks the square and signed exclusions independently of numerical optimizers or external code datasets. The same bundle checks the arithmetic for the [ten-cut consequence](D160-W13-TEN-SHAPE-MULTIPLICITY.md).
