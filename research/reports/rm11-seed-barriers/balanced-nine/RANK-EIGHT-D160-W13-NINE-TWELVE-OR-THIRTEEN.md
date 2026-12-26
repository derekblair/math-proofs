# Every low-pair nine-site cut uses twelve or thirteen corrections

At the thirteen-correction endpoint in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), every nine-site spectral side with at most one collapsed correction pair must use **exactly twelve or thirteen** occupied local corrections. The [previous replay](RANK-EIGHT-D160-W13-NINE-COUNT-FLOOR.md) excluded up to ten. The new exact replay excludes eleven across all full-rank signed charts; deficient charts were excluded separately. The thirteen-correction endpoint as a whole is open and the half-distance cap stays 160. This is not an end-to-end Lean result.

## Eleven-correction census

The signed-affine scalar screen has exactly two count-eleven rows: positive extra 3 and positive extra 15, of centered weights 87 and 81. Circuit length eight never reaches this search. The exact replay finds:

| Extra | Zero-pair mean budgets | One-pair mean budgets | Passing either |
| --- | ---: | ---: | ---: |
| 3 | 1,061 | 1,020 | 0 |
| 15 | 66,221 | 46,344 | 0 |

The budgets count representative evaluations, not distinct Boolean functions. The predicate combines exact scalar palette and phase-rank restrictions, signed pins, radical capacity, and the opposite-side mean requirements.

## Ordered orbit search

Fix a canonical positive placement, the extra masks and the peak. At any negative branch, partition the still eligible sites into orbits under the coordinate permutations that also fix the already selected negative points. The coordinate cells are given by membership in each fixed bitmask; two sites belong to the same orbit exactly when their numbers of ones in each cell agree. Removing complete earlier orbits preserves the current group. Choose the earliest orbit containing any point of an actual completion, map one selected point to its fixed representative, and branch on that representative, dropping earlier orbits. After fixing the representative the next stabilizer preserves the remaining eligible set. Inductively every completion has a representative explored by some branch. The search does not assume different branches are disjoint solution orbits; it only needs coverage. The proof is valid for both numbers of occupied paired local positions, because these permutations preserve centered zeros and signs.

The implementation applies this branching twice and then uses the previous exact solver. It assigns a monotone ID to every leaf call before sharding by residue modulo four. The four runs for each row therefore cover every leaf call. An independent test uses literal coordinate permutations on 216 fixtures to check the branch representative construction. The terminal audit checks both signed rows, the full shard manifest, and zero opposite-mean passes in every shard.

## A forced one-point omission

For punctured spectra, the [compatibility census](RANK-EIGHT-D160-W13-ALL-CORRECTION-CLIQUES.md) already forces a low-pair nine-site chart with fewer than thirteen local corrections in 35,127, 31,366, 31,506, and 35,127 of the 35,257 spectra, respectively for correction rank at most six, seven, eight, or nine. In those cases there must now be a **twelve-correction** chart.

Write t for the XOR of the thirteen global corrections and π for the local projection. A twelve-correction chart uses the projections of the corrections after omitting a single global point e. This includes the case of a collapsed pair: the pair must occupy one local position, so omitting either member gives the same projected set. Thus π(t+e) represents the chart's linear coloop form, independently of the spectral signs. A thirteen-correction chart instead prescribes the global adjusted signs on its entire side. These are compatible constraints on one global correction set, not choices for each chart in isolation.

## Replay

Decode and unpack `w13-nine-eleven-evidence.tar.gz.b64` in a clean directory. See `w13-eleven-orbit-replay.txt` for the eight exact runs. The independent audit, orbit control, C++ source, scalar screen and exact run evidence are included.
