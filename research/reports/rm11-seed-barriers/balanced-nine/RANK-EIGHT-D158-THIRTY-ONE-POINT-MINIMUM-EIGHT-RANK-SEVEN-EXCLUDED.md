# Rank seven is excluded on the short side of the minimum-eight cut

In the 31-point, affine-rank-eight, weight-136, half-distance-158
reduction of [Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the minimum-eight branch is now excluded at short tangent rank seven.
The one retained chart at this rank has centered Walsh weight 85.
The [previous replay](RANK-EIGHT-D158-THIRTY-ONE-POINT-LOW-CUT-PHYSICAL-REPLAY.md)
excluded local counts 3, 5, 7 and 9; this run excludes the last count,
11. Short tangent ranks below six were excluded separately, so
minimum eight now requires short tangent rank six. Minimum nine
and the full conjecture remain open.

The new 11-correction run covers all eight residues of a single
left-XOR partition. It checked 7,282,540,465 nominal ordered pairs
before the scalar stage. The 7,038 pins led to 2,232 residue-orbit
entries and 2,260 physical mean calls, all negative. Orbit entries
may repeat across residues. No partial or interrupted shard counts
as an exclusion.

Five more short-rank-six scopes also produced complete zero-survivor
records:

| Minimum cut | Chart | Corrections | Centered weight | Nominal ordered pairs |
| --- | --- | --- | --- | --- |
| 8 | 3 | 10 | 76 | 11,427,948,649 |
| 8 | 5 | 10 | 112 | 5,575,167,917 |
| 9 | 2 | 10 | 84 | 538,019,241 |
| 9 | 3 | 10 | 90 | 27,311,117,077 |
| 9 | 5 | 10 | 78 | 3,600,519,387 |

None of these five scopes passed the preceding signed pin stage,
so no opposite-side mean call was needed. Including the 11-correction
case, there are now 28 distinct exclusions among the 60 scopes
in the high-rank minimum-eight and minimum-nine atlas.

Use the prior source archive and run the physical replay script
for each listed scope, with eight residues for the chart-0
11-correction case. The new audited records are supplied with this
report. All results here use exact integer computation, not
end-to-end Lean verification or a solution to the full conjecture.
