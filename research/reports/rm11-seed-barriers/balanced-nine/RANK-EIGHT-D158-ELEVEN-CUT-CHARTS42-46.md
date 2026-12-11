# Exact replay excludes chart 42 and both chart 46 budgets

All eight left-XOR residues in each scope finished under the
canonical phase-table executable. Each of the 24 sealed input
and terminal block audits passed independently.

| Chart | Corrections | Walsh weight | Ordered budget pairs | Physical mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 42 | 11 | 85 | 256,111,853,068 | 51,321 | 0 |
| 46 | 10 | 82 | 183,393,943,098 | 248,144 | 0 |
| 46 | 12 | 82 | 95,228,547,601 | 184,580 | 0 |

The affine-rank-eight, 31-point, minimum-eleven branch now has
63 of 167 chart/budget pairs excluded by external exact computation.
These are not Lean certificates for the exclusions. The published
problem remains open. Counts are physical, not distinct orbits.

Run: bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-phase-table
Audit: python3 audit-shards.py CHART CORRECTIONS 8 m31-phase-table
