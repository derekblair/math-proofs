# Chart 23 excluded at ten and twelve corrections

The two rows use all eight left-XOR residues of the phase-table
enumerator. Input and executable hashes and all sealed replay blocks
were checked independently.

| Chart | Corrections | Walsh weight | Ordered budget pairs | Mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 23 | 10 | 76 | 13,715,548,805 | 1,904 | 0 |
| 23 | 12 | 76 | 6,399,591,685 | 6,101 | 0 |

Mean-test counts refer to physical replay; repeated orbits across
residues or outside-point budgets are possible. This brings the
rank-eight, 31-point, minimum-eleven branch to 29 of 167 excluded
chart/budget pairs by external exact computation, not by Lean.
Neither the branch nor the published open problem is resolved.

```sh
bash run-sharded-durable.sh 23 10 76 8 m31-phase-table
bash run-sharded-durable.sh 23 12 76 8 m31-phase-table
python3 audit-shards.py 23 10 8 m31-phase-table
python3 audit-shards.py 23 12 8 m31-phase-table
```

## Experimental capacity shortcut

For a candidate quota with uncorrected zeros in a half, subtract the
threshold and four times the outside count to get a budget B for
selected inside points in that half. Reject immediately at B < 0;
accept immediately if B is at least the number of selected inside
points. Otherwise count down and stop at the first excess. This is
a rearrangement of the original integer count, not a new relaxation.

The experimental source passed 40,000 independently seeded integer
controls. With CAPACITY_FAST=1 and VALIDATE_CAPACITY_FAST=1 the entire
chart 38 nine-correction output is byte-identical to the earlier XOR
gate run. The production chart 23 counts above did not use the
shortcut; no speedup or formal verification is claimed for it.
