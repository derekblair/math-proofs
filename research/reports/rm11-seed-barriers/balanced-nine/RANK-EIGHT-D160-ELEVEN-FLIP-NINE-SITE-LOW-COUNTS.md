# Eleven flips narrow to nine, ten, or eleven sites with small pair caps

**Audit correction (Dec 4):** The opposite centered weight is `128 + totalFlips − 3p − localWeight`. The earlier generic replay used a wrong expression when the total was not fifteen. The results below have been recomputed at the correct opposite weight and site count. Larger-count claims are not restored without replay.

This is an exact partial result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It does not settle the eleven-flip branch or provide Lean verification.

The [short-direction reduction](RANK-EIGHT-D160-ELEVEN-FLIP-SHORT-DIRECTIONS.md) gives a 29-site dimension-nine affine code of minimum distance nine or more. There are at least 22 short directions of sizes 9–11. If there are at least 28, at least one has at most one collapsed pair: 55 total pairs can cover at most 27 directions with two or more. Otherwise use the [length-29 residual test](RANK-EIGHT-D162-EIGHT-FLIP-RESIDUAL-SPLIT.md). Its 28-direction cap rules out size 11 entirely within that restricted shelf. This calculation involves only the 29 spectral sites, so it also applies here. At least four directions of size nine or ten then have at most two pairs. Thus it suffices to consider sizes nine and ten with at most two pairs, or size eleven with at most one.

## Corrected nine-site replays

The earlier local tests through six corrections remain in force. In each case below the opposite side has 20 occupied spectral sites. The rank-six column counts phases after any early correlation tests used by the driver. A second replay with the opposite-energy test entirely disabled also rejected the weight-81 seven-correction case; it independently rejected the thirteen-flip weight-84 eight-correction case.

| Corrections | Centered weight | Scalar | Rank six | Signed pins | Opposite means rejected |
|---:|---:|---:|---:|---:|---:|
|7|81|475,380|187,020|24,840|25,200|
|8|90|0|0|0|0|
|8|84|2,720,691|304,263|0|0|

For the exceptional deficient weight-72 eight-circuit, all 42 opposite mean checks fail with the corrected energy. The other deficient low counts fail by the earlier local conditions. Thus a nine-site direction of the required pair cap needs at least 9 corrections. Larger nine-site counts are still awaiting corrected replay.

```bash
cd exploratory
g++ -O3 -std=c++20 rank-eight-d160-full-nine-ten-phase-w11.cpp -o /tmp/rm9-replay
/tmp/rm9-replay 11 7 15 -1 1 0 2
/tmp/rm9-replay 11 8 15 -1 -1 0 2
/tmp/rm9-replay 11 8 3 -1 -1 0 2
g++ -O3 -std=c++20 rank-eight-d160-w11-size9-r6-k8-circuit.cpp -o /tmp/rm9-circuit
R6_TOTAL=11 R6_MAXP=2 /tmp/rm9-circuit 8 0 15 51 72 1 1 1 0
```
