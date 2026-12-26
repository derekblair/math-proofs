# Two more eleven-correction scopes passed exact replay

The rank-eight, 31-point, minimum-eleven branch now has 11 of its
167 signed chart/correction scopes excluded. These are only restricted
cases from the reduction for Lou–Xu–Wang Open Problem 1, which remains
open. Neither exclusion is Lean-certified.

| Chart | Corrections | Weight | Ordered budget pairs | Orbits | Mean tests | Survivors |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 11 | 85 | 168,559,862,745 | 13,895 | 14,523 | 0 |
| 10 | 11 | 85 | 292,958,267,257 | 12,933 | 14,277 | 0 |

These are complete unsharded external replays from the immutable
representative files in the first bundle. Use the previously published
suffix-XOR runner:
`bash run-local.sh 8 11 85 0 1 m31-right-xor-gate` and
`bash run-local.sh 10 11 85 0 1 m31-right-xor-gate`.
The terminal-record file includes raw results and SHA-256 hashes. The
aggregate ledger records all completed cases; it gives no terminal
credit for an incomplete residue partition.
