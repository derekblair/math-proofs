# Nine-site normals in a four-space number at most two

Take 27 distinct binary points in dimension eight with all nonzero linear weights in {10,12,14,16,18}. If the weight-18 directions span at most four dimensions, their number is at most two. This also brings original correction rank **four** in the thirteen-correction endpoint of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4) into the two-shape ten-cut reduction: rank four needs at least **25** qualifying ten-site cuts. These are exact necessary restrictions, not verified in Lean and not the full conjecture.

## Coverage of the earlier spectral tests

Write H for the set of weight-18 forms. A four-space contains at most eight of them: the sum of the weights of its fifteen nonzero forms is at most 8·27, and at least 18|H|+10(15−|H|). A three-space contains at most four by the same calculation. Also two additive lines in H cannot intersect, by the [uniqueness of the deficient nine-side plane](RANK-EIGHT-D160-W13-DEFICIENT-LINE.md). In fact an additive triple of weight-18 forms forces the partition (0,9,9,9), so these lines correspond to exactly that deficient geometry.

Counts [three](D160-W13-THREE-NINE-CUTS-EXCLUDED.md), [four](D160-W13-FOUR-NINE-CUTS-EXCLUDED.md), and [five](D160-W13-FIVE-NINE-CUTS-EXCLUDED.md) are already ruled out without any span bound. For the remaining counts, exhaust the subsets of the fifteen nonzero points of a four-space, rejecting five in a three-space or intersecting additive lines. Take the orbits under all 20,160 invertible linear maps.

| Size | Remaining subsets | Orbits | Representatives already tested |
| --- | ---: | ---: | --- |
| 6 | 2,380 | 3 | (1,2,3,4,8,12), (1,2,3,4,8,13), (1,2,4,7,8,11) |
| 7 | 120 | 1 | (1,2,4,7,8,11,13) |
| 8 | 15 | 1 | (1,2,4,7,8,11,13,14) |

Every orbit has a representative in the prior exact rank-four spectral inventories. For six, use the [full signed-lift replay](RANK-SEVEN-D160-W13-AT-MOST-FIVE-NINE-CUTS.md); for seven, the [joint fiber-subspace replay](RANK-SEVEN-D160-W13-AT-MOST-SIX-NINE-CUTS.md); for eight, [integer Walsh inversion](RANK-SEVEN-D160-W13-AT-MOST-SEVEN-NINE-CUTS.md). Those tests depend only on the spectral hypotheses and their exhibited normal sets, not on the correction-rank-seven provenance of the normal lists. Therefore they exclude all three counts here.

Rebuild the systematic six-to-eight normal lists with `rank-seven-d160-w13-six-matroid-1352.cpp 5` from the six-cut bundle (compile it first), as named `w13-rank7-six-matroid-1352.log`, then run [the coverage checker](w13-rank-four-normal-coverage-1432.py). The checker raises an error if any orbit lacks an already-tested representative.

## Rank-four ten cuts

Every nine-site normal is a difference of correction points. At original correction rank four those differences span at most four dimensions, so the preceding bound applies. The no-nine exclusion then forces c₉∈{1,2}. The total number h of repeated correction directions is at most 15. The [ten-coloop bound](D160-W13-TEN-SHAPE-MULTIPLICITY.md) yields at least 52−15−10c₉ qualifying cuts initially, positive in both cases. The earlier punctured-spectrum exclusion makes the anchored shape census applicable; it gives c₁₀≥65 or 58. Substitution into c₉+c₁₀−h−10c₉ gives 41 or 25 qualifying cuts, respectively. The only unsigned types are (4,8,8) and (6,6,8); the existing local replay forces at least eight local corrections at every such cut.
