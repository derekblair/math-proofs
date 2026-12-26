# Three more exact exclusions at eleven corrections

Each scope ran all eight left-XOR residues. The independent
provenance and replay audit verified all 24 terminal records.

| Chart | Walsh weight | Ordered budget pairs | Physical mean tests | Live |
|---:|---:|---:|---:|---:|
| 39 | 79 | 107,129,064,289 | 435,517 | 0 |
| 44 | 85 | 102,661,936,529 | 23,347 | 0 |
| 45 | 85 | 227,349,928,258 | 18,481 | 0 |

The rank-eight, 31-point, minimum-eleven branch now has 60 of 167
chart/budget pairs excluded by exact external computation. In
particular, 21 of its 49 eleven-correction cases have been excluded.
The tests may count repeated orbits or distinct outside quotas per
pin. These are not Lean certificates; the original problem remains
open.

```sh
bash run-sharded-durable.sh 39 11 79 8 m31-phase-table
bash run-sharded-durable.sh 44 11 85 8 m31-phase-table
bash run-sharded-durable.sh 45 11 85 8 m31-phase-table
python3 audit-shards.py 39 11 8 m31-phase-table
python3 audit-shards.py 44 11 8 m31-phase-table
python3 audit-shards.py 45 11 8 m31-phase-table
```
