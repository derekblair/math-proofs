# Eleven flips narrow to nine, ten, or eleven sites with small pair caps

**Audit correction (Dec 4):** The earlier opposite-mean replay used the wrong opposite centered weight for a total other than fifteen flips. The correct sum of the two centered weights is `128 + totalFlips − 3p`. Affected mean-based exclusions below have been withdrawn pending corrected replay. Local tests, correlation-only exclusions, and the affine-code arguments do not use that mistaken energy input. The fifteen-flip calculations are unchanged.

This is an exact partial result at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). It does not settle the eleven-flip branch or provide Lean verification.

The [short-direction reduction](RANK-EIGHT-D160-ELEVEN-FLIP-SHORT-DIRECTIONS.md) gives a 29-site dimension-nine affine code of minimum distance nine or more. There are at least 22 short directions of sizes 9–11. If there are at least 28, at least one has at most one collapsed pair: 55 total pairs can cover at most 27 directions with two or more. Otherwise use the [length-29 residual test](RANK-EIGHT-D162-EIGHT-FLIP-RESIDUAL-SPLIT.md). Its 28-direction cap rules out size 11 entirely within that restricted shelf. This calculation involves only the 29 spectral sites, so it also applies here. At least four directions of size nine or ten then have at most two pairs. Thus it suffices to consider sizes nine and ten with at most two pairs, or size eleven with at most one.

The local palette, rank and pin exclusions through six corrections are unchanged. The subsequent seven-, eight- and nine-correction exclusions that rely on opposite means are withdrawn pending corrected replays. The two-way short-side and pair-cap reduction above remains verified.
