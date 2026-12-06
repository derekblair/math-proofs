# Charts 9 and 11 excluded at twelve corrections

Two more chart/correction scopes from the rank-eight, 31-point,
minimum-eleven branch have complete numeric-order suffix-XOR replays.

| Chart | Corrections | Weight | Ordered budget pairs | Mean tests | Live |
|---:|---:|---:|---:|---:|---:|
| 9 | 12 | 88 | 68,126,511,410 | 4 | 0 |
| 11 | 12 | 82 | 89,981,290,192 | 60,515 | 0 |

The second row had 7,105,762 palette and phase hits and 207,127 compatible
pins before the 60,515 quotient mean tests. Neither complete replay found
a survivor. Use the existing work tree and binaries with:

```sh
bash run-local.sh 9 12 88 0 1 m31-right-xor-gate
bash run-local.sh 11 12 82 0 1 m31-right-xor-gate
python3 audit-coverage.py
```

There are now 15 exact exclusions among 167 scopes, distributed 2/6/7
across ten, eleven and twelve corrections. These are exact external
computation, not Lean-certified exclusions or a solution to the full
Lou–Xu–Wang problem.
