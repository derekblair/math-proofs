# Eleven flips narrow to nine, ten, or eleven sites with small pair caps

This is an exact partial result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It does not settle the eleven-flip branch or provide Lean verification.

The [short-direction reduction](RANK-EIGHT-D160-ELEVEN-FLIP-SHORT-DIRECTIONS.md) gives a 29-site dimension-nine affine code of minimum distance nine or more. There are at least 22 short directions of sizes 9–11. If there are at least 28, at least one has at most one collapsed pair: 55 total pairs can cover at most 27 directions with two or more. Otherwise use the [length-29 residual test](RANK-EIGHT-D162-EIGHT-FLIP-RESIDUAL-SPLIT.md). Its 28-direction cap rules out size 11 entirely within that restricted shelf. This calculation involves only the 29 spectral sites, so it also applies here. At least four directions of size nine or ten then have at most two pairs. Thus it suffices to consider sizes nine and ten with at most two pairs, or size eleven with at most one.

For nine-site directions, the earlier local palette, rank and pin exclusions through six corrections are independent of the opposite size. The other local rejections through eight also transfer except for the two full-rank templates at eight, the full-rank template at seven, and the deficient weight-72 circuit at eight. Their opposite-side tests are recomputed with twenty occupied sites. The full-rank solver reconstructs the quadratic phase from the signed count modulo sixteen, and uses the radical to enforce the necessary correlation before building the Walsh signs.

| Corrections | Centered weight | Scalar | Rank-six after early tests | Pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|7|81|475,380|187,020|24,840|25,200|
|8|84|2,720,691|304,263|0|0|
|8|90|0|0|0|0|
|9|81|7,780,560|1,640,976|28,416|34,464|
|9|87|2,652,480|275,040|4,320|7,200|

In the deficient weight-72 eight-circuit case the 14 signed-pin representatives each undergo the three pair-budget tests. All 42 fail. The two nine-correction templates have full rank and positive extra masks 15 and 3. All their opposite checks fail as well. Thus a nine-site direction with at most two pairs needs at least ten corrections.

```bash
cd exploratory
python3 rank-eight-d162-w8-residual-exact.py
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-phase-w11.cpp -o /tmp/rm9-eleven-short
/tmp/rm9-eleven-short 11 7 15 -1 1 0 2
/tmp/rm9-eleven-short 11 8 3 -1 -1 0 2
/tmp/rm9-eleven-short 11 8 15 -1 -1 0 2
/tmp/rm9-eleven-short 11 9 15 -1 1 0 2
/tmp/rm9-eleven-short 11 9 3 -1 1 0 2
g++ -O3 -std=c++20 rank-eight-d160-w11-size9-r6-k8-circuit.cpp -o /tmp/rm9-eleven-circuit
R6_TOTAL=11 R6_MAXP=2 /tmp/rm9-eleven-circuit 8 0 15 51 72 1 1 1 0
```
