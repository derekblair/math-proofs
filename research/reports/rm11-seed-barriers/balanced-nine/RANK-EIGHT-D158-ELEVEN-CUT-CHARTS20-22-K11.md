# Charts 20 and 22 excluded at eleven corrections

Each row has eight sealed left-XOR residue runs and passed the
independent provenance and block audits.

| Chart | Corrections | Weight | Ordered budget pairs | Mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 20 | 11 | 85 | 896,608,400,773 | 569,060 | 0 |
| 22 | 11 | 97 | 10,391,925,388 | 0 | 0 |

Chart 22 has no scalar palette survivor, and is the first chart
completed with the exact phase-table variant. Chart 20 used the
prior orbit-mask variant. The mean-test total can repeat orbits
across residues or tested outside-point budgets. The aggregate records
27 of 167 external exact exclusions in the rank-eight, 31-point,
minimum-eleven branch. The separate chart 21 partition is incomplete.
Neither the full branch nor the original published problem is solved,
and neither new exclusion is Lean-certified.

```sh
bash run-sharded-durable.sh 20 11 85 8 m31-orbit-mask
bash run-sharded-durable.sh 22 11 97 8 m31-phase-table
python3 audit-shards.py 20 11 8 m31-orbit-mask
python3 audit-shards.py 22 11 8 m31-phase-table
```
