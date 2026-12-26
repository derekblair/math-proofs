# Six more exact exclusions, including all residues of chart 21

| Chart | Corrections | Walsh weight | Residues | Ordered budget pairs | Physical mean tests | Surviving tests |
|---:|---:|---:|---:|---:|---:|---:|
| 21 | 10 | 82 | 32 | 960,279,458,280 | 15,899,966 | 0 |
| 33 | 11 | 85 | 8 | 64,032,730,983 | 3,280 | 0 |
| 34 | 11 | 73 | 8 | 1,046,781,219 | 160 | 0 |
| 35 | 11 | 97 | 8 | 1,731,001,572 | 0 | 0 |
| 36 | 10 | 76 | 8 | 30,997,049,581 | 0 | 0 |
| 36 | 12 | 76 | 8 | 9,735,676,604 | 8,665 | 0 |

Chart 21 uses one complete, homogeneous phase-table partition; its
older orbit-mask residues were not added to its coverage. All 72
residue provenance and block checks passed. The terminal ordered-pair
count is not a count of distinct physical candidates. Mean replay
counts can repeat orbits under a symmetry or different budgets.

This is 51 of 167 externally excluded chart/budget pairs in the
rank-eight, 31-point, minimum-eleven branch. None of these exclusions
is certified end-to-end in Lean. The original problem remains open.

Reproduce each row with:
```sh
bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT RESIDUES m31-phase-table
python3 audit-shards.py CHART CORRECTIONS RESIDUES m31-phase-table
```
