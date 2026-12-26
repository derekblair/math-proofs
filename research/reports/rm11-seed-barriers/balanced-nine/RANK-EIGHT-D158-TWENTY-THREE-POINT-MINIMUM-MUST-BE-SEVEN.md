# A 23-point spectrum at distance 158 must have minimum cut seven

In the weight-136 rank-eight residue of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), any 23-point spectrum at distance 158 now has minimum cut **seven**, and a seven-point minimum cut has affine rank four or five. This completes the six-point exclusion in that branch. It does not exclude the remaining seven-point cases, settle distance 156, or solve the original existence problem. The result is an exact computational exclusion, not a Lean proof.

The [existing cut bounds](RANK-EIGHT-D158-TWENTY-THREE-POINT-MINIMUM-AT-LEAST-SIX.md) leave six or seven. A [six-point minimum cut must be an affine basis](RANK-EIGHT-D158-TWENTY-THREE-POINT-SIX-CUT-REQUIRES-AFFINE-BASIS.md) and requires [18 or 20 local corrections](RANK-EIGHT-D158-TWENTY-THREE-POINT-SIX-BASIS-AT-LEAST-EIGHTEEN.md). The grouped moment census in the [sixteen-correction reduction](RANK-EIGHT-D158-TWENTY-THREE-POINT-SIX-BASIS-SIXTEEN-REQUIRES-EIGHT-OR-TEN-SUPPORT.md) leaves support counts 2,4,6,8,10,12,14 at 18 corrections, and those plus 16,18 at 20. Earlier certificates rule out [support two](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-AFFINE-BASIS-TWO-PINS-ALL-COUNTS.md), [support four and six](RANK-EIGHT-D158-TWENTY-THREE-POINT-SIX-BASIS-FOUR-SIX-SUPPORT-EXCLUDED.md), [ordinary four](RANK-EIGHT-D158-TWENTY-THREE-POINT-SIX-BASIS-FOUR-ORDINARY-EXCLUDED.md), and [ordinary two](RANK-EIGHT-D158-TWENTY-THREE-POINT-SIX-BASIS-TWENTY-TWO-ORDINARY-EXCLUDED.md).

## Remaining finite cases

Fix the smaller side. For six ordinary sites use the known six-circuit charts. For eight or ten fixed sites, enumerate every signed low occupancy with its actual zero-cell count and low XOR, modulo signed permutations preserving the radical. Realize its full required XOR at high coordinates; the next stage still checks every compatible lift, not just that initial realization. Capacity uses actual ordinary zero cells and the applicable loss budget. Pairing the two low scalar palettes gives an exact mate constraint for the variable row. Invert it by paired inverse intervals for interior radicals or dyadic integral fibers for transverse ones.

Lift the complete signed low rows with their actual multiplicities, anchoring an affine basis of occupied low cells. At an interior radical, each high-coordinate phase difference must be affine; the enumeration tests all high-frequency columns before checking the full transform, rank and pins directly. Opposite-mean checks use verified exact pruning. Interior orbit reduction uses signed basis permutations and actual affine high shears followed by high linear basis changes; the emitted representatives are themselves directly checked rows.

| Corrections | On phase support | Projected rows | Local signed pins | Exact mean tests |
|---:|---:|---:|---:|---:|
| 18 | 8 | 548 | 7,764 | 1,801 |
| 18 | 10 | 22,022 | 19,600 | 1,649 |
| 18 | 12 | 51,016 | 36,900 | 12,741 |
| 20 | 8 | 0 | 0 | 0 |
| 20 | 10 | 1,321 | 0 | 0 |
| 20 | 12 | 1,570 | 6,636 | 476 |
| 20 | 14 | 27,058 | 32,888 | 79 |

All 16,746 opposite-mean tests fail. The opposite fixing direction for 20 corrections and support 10 independently gives 219 projected rows and zero pins. With minimum cut six excluded, only minimum cut seven remains at this distance: [rank three](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-CUT-AT-LEAST-SIXTEEN.md) and [rank six](RANK-EIGHT-D158-TWENTY-THREE-POINT-SEVEN-BASIS-EXCLUDED.md) were already excluded for that branch.

Decode and unpack the [exact replay](w136-m23-min6-r5-distance158-remaining-2347.tar.gz.b64) and run `bash replay.sh` with Python 3 and C++20. The earlier certificates linked above are separate replays.
