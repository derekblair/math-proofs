# Nine-site cuts must carry at least three correction pairs

This is an exact necessary condition for the thirteen-correction endpoint in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). Every nine-site spectral cut has at least **three** collapsed correction pairs. Previous replays excluded zero and one. The argument handles full-affine-rank and deficient nine-site sides separately. It does not solve the nonpunctured endpoint or change the half-distance cap 160. No end-to-end Lean verification is claimed.

## Exact two-pair replay

At exactly two collapsed pairs there are only eleven distinct projected correction sites, so the local count k is at most eleven. For full affine rank, the budget-two scalar screen still gives the same signed shelf; within this count limit eleven signed rows remain. The ordered orbit solver replays all eleven signed rows, with a separate minimum-pair flag restricting to exactly two. In the radical-capacity filter, using max(occupied pairs, 2) is necessary because the full lift has two pairs. The only nonterminal modulo-four residues were 0 and 3 of the extra-15 count-eleven row, and both were replaced by their four modulo-sixteen children. The strict audit requires 50 terminal shards, zero surviving means, and exact disjoint residue coverage.

For affine-rank-six (deficient) sides, independently replay both the half-XOR and zero-XOR modes of the [previous signed classification](RANK-EIGHT-D160-W13-DEFICIENT-ONE-PAIR-EXCLUDED.md). At k=0 or 2 the scalar palette alone fails; at k=4 the moment and phase-flag tests fail. The rerun includes the three literal count-six zero-XOR shapes, followed by the seven half-XOR and six zero-XOR affine classes at k=8 and k=10. Each runs with zero, one, and two occupied paired positions. All 48 exact-two-pair runs terminate, with 68,040 mean budgets and no survivor. Here occupied paired positions and total collapsed pairs are deliberately distinguished: the opposite-side completion can use a pair not occupied on the short side.

## Global bounds and a rigid rank-nine deficient branch

Let H be the set of nine-site normals. In the even spectral evaluation, these are the weight-18 directions; other nonzero directions have weights at least ten. For any r-dimensional subspace U of directions, summing all its word weights gives at most 27·2^(r−1), because each spectral point annihilates every direction in U or evaluates to one on exactly half. Consequently
`|H ∩ U| ≤ floor((7·2^(r−1)+10)/8)` for r≥1. In particular a three-dimensional subspace contains at most four nine-site normals.

Combining this fact with the exact [overlap relation census](RANK-EIGHT-D160-W13-RANKED-PAIR-SHELF.md) gives:

| Original correction rank | Upper bound on nine-site normals | Upper bound on their span |
| ---: | ---: | ---: |
| 4 | 8 | 4 |
| 5 | 15 | 5 |
| 6 | 15 | 6 |
| 7 | 15 | 5 |
| 8 | 7 | 4 |
| 9 | 4 | 3 |

Rank below four cannot contain thirteen distinct points. Ranks four and five use the subspace inequality directly. The remaining rows use the count and rank of directions having at least three correction pairs. At rank nine this repeated direction set spans at most three, and the subspace inequality reduces its allowable nine-site subset from seven to four.

In rank nine, a deficient nine-side forces an even more specific correction layout. Its three nine-site normals form a binary plane U. Partition the thirteen corrections into U-cosets. Their original rank nine implies at least eight occupied cosets. Each coset has at most four points; the three directions of U together count all within-coset pairs. At least three per normal means at least nine such pairs. The only possible occupancy vector is **4, 3, 1, 1, 1, 1, 1, 1**. The eight quotient sites are affinely independent, since the quotient has affine rank seven. Consequently the only other repeated directions are the four differences between the full and triple cosets, each also of multiplicity three. Thus the entire repeated direction set is the seven nonzero points of one three-space; every other pair direction occurs only once. An independent exact occupancy enumeration and 512 direct XOR pair checks confirm this layout.

## Rank nine must use at least five coloop-free low-pair ten cuts

Let c9 and c10 denote the numbers of nine- and ten-site directions. The earlier short-direction count gives c9+c10≥52, and the table above gives 1≤c9≤4. At original rank nine, [the pair histograms](RANK-EIGHT-D160-W13-RANKED-PAIR-SHELF.md) allow at most thirteen repeated normals when c9=1, eleven when c9=2, and only seven when c9≥3. The last case occurs because the only histogram with at least three directions of multiplicity three or more has seven triple directions and no doubles.

If h is the corresponding repeated-direction bound, at most h−c9 ten-site directions can be repeated: all c9 nine-site directions are already repeated. By the [short-cut graph bound](RANK-EIGHT-D160-W13-TEN-COLOOP-GRAPH.md) there are also at most 10·c9 coloop-bearing ten-site directions. Thus at least c10−(h−c9)−10·c9 ≥ 52−h−10·c9 ten-site directions have neither obstruction. The least lower bound over c9=1,2,3,4 is **five**. This narrows the rank-nine branch to the three coloop-free ten-site support shapes; it does not yet exclude them.

## Replay

The archive includes the exact scalar sources, two C++ variants, manifests, both terminal audits, the classified row representatives and exact outputs. For the full-affine-rank replay use total 13, cap 2, `R7_MINPAIR=2` and depth-three ordered orbit branching. The deficient replay uses `R6_TOTAL=13 R6_MAXP=2` and the registered XOR-mode and occupied-pair settings. No externally classified spectra are needed for this local extension.
