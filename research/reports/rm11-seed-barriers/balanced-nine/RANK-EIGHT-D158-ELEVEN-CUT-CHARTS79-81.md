# Six exact exclusions across charts 79 through 81

Each row is a complete eight-residue right-three-plane partition.

| Chart | Walsh weight | Corrections | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- | --- |
| 79 | 94 | 10 | 46,514,349,925 | 0 | 0 |
| 79 | 94 | 12 | 96,421,356,846 | 0 | 0 |
| 80 | 76 | 10 | 31,960,010,592 | 486,858 | 0 |
| 80 | 76 | 12 | 11,469,677,002 | 172,945 | 0 |
| 81 | 82 | 10 | 130,707,327,668 | 4,842 | 0 |
| 81 | 82 | 12 | 66,730,104,706 | 11,160 | 0 |

All 48 residues passed provenance and sealed-block audits. Independent
quota recounts matched all reported physical calls per residue. Two
further chart 21 orbit-mask residues also passed their block checks,
without closing that chart.

Replay each row with
`bash run-sharded-durable.sh CHART CORRECTIONS WEIGHT 8 m31-right-three-planes`.
The ledger has 120 of 167 exact external exclusions in one branch.
These are not Lean certificates or a solution of the full conjecture.
