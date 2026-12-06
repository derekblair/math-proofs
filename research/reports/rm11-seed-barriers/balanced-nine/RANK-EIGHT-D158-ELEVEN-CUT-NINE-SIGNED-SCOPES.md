# Nine signed eleven-cut scopes excluded by exact replay

Four new chart/correction scopes of the rank-eight, 31-point, minimum-eleven
branch have no survivors. Each used a complete unsharded exact run with the
previous suffix-XOR gate, followed by orbit and physical mean checks.

| Chart | Corrections | Weight | Ordered budget pairs | Mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 1 | 11 | 85 | 34,351,002,422 | 31 | 0 |
| 2 | 11 | 91 | 1,641,023,372 | 0 | 0 |
| 5 | 11 | 85 | 28,415,622,966 | 2,189 | 0 |
| 6 | 12 | 88 | 216,746,778,290 | 654 | 0 |

Use the workspace layout and build instructions in the initial and
suffix-XOR notes. Replay each row with
`bash run-local.sh CHART CORRECTIONS WEIGHT 0 1 m31-right-xor-gate`.
The new raw terminal lines are in `min11-xor-second-terminal-records.txt`;
store each under its bracketed filename in `k10-12/results/`. The
aggregate coverage audit checks all unsharded and complete residue
partitions, reconciles a same-domain differential without double counting,
and refuses to count partial partitions as terminal. A nonzero live count
would be listed separately from an exclusion.

Nine of 167 signed scopes are excluded: two at ten corrections, three
at eleven, four at twelve. This does not settle the branch or Lou–Xu–Wang
Open Problem 1. The search records are external exact computation, not
Lean certificates.
