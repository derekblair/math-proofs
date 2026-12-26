# Fifteen flips at half-distance 160 force an eight- or nine-site direction

This starts the 15-flip branch of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), after the [17-flip branch was excluded](RANK-EIGHT-D160-SEVENTEEN-FLIPS-EXCLUDED.md). It does not exclude the 15-flip branch and is not Lean-verified.

There are 25 sites and their affine span has dimension eight. The local palette and sign tests used in the [seventeen-flip short-direction reduction](RANK-EIGHT-D160-SEVENTEEN-FLIP-SHORT-DIRECTIONS.md) exclude sizes at most five at every possible correction count for fifteen flips. These local tests do not depend on the opposite size or total distance.

For size six the same local phase and moment screen leaves only the rank-five weight-84 shape with 12 or 14 local corrections: a six-site side is deficient and its correction count even, so sixteen is no longer possible. At 12 corrections the earlier [paired local replay](RANK-EIGHT-D164-FIFTEEN-FLIP-XOR-DIRECTIONS.md) excludes all cases with at most three occupied paired positions, which is now the entire range. At 14 corrections the [size-six rank-five replay](RANK-EIGHT-D160-SEVENTEEN-FLIP-SIZE6-RANK5.md) has no opposite-correlation passes for any (j\le3) at its old, weaker threshold. The local palette, phase and pin checks are unchanged. Decreasing total flips from 17 to 15 increases the opposite size by two and decreases the opposite correction count by two, while keeping the same local centered weight and total pairs; this raises the required correlation by four. Thus 14 corrections remain impossible. This argument uses only the correlation stage, not an assumption that the old opposite-mean exclusion transfers to a different opposite size.

If there were neither an eight- nor a nine-site side, the shorter side sizes would lie in ({7,10,11,12}). For their directional counts (a,b,c,d), Parseval gives
[
 a+b+c+d=255,qquad121a+25b+9c+d=5775.
]
Evaluate all affine forms on the 25 spectral sites to get a dimension-nine binary code. Its coefficient vector consists of one each at weights 0 and 25 and one complementary pair per nonconstant direction. The exact second moment leaves 1,948 candidate distributions. The integral nonnegative dual coefficient tests at degrees four and six leave 121 and zero, respectively. Thus some eight- or nine-site direction exists, regardless of whether a seven-site direction exists.

Run `python3 exploratory/rank-eight-d160-fifteen-flip-short-directions.py` from the report directory for the code calculation.
