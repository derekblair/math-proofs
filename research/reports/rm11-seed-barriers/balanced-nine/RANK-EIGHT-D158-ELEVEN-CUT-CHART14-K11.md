# Chart 14 excluded at eleven signed corrections

All eight left-XOR residue replays are terminal. Chart 14 has weight 79.
The exact numeric-order suffix-XOR search counted 475,360,071,711 ordered
budget-compatible pairs. The physical quotient stages ran 8,124,526 exact
mean checks across the eight residues and found zero survivors. That
count includes repeated orbits across different shards or tested budgets
and is not a distinct-orbit total.

This is 16 of 167 exact external exclusions in the rank-eight, 31-point,
minimum-eleven branch, not an end-to-end Lean result or a solution to the
published problem. Chart 12 at twelve corrections remains incomplete
in the accompanying ledger. Replay chart 14 with the prior sources:

```sh
bash run-sharded.sh 14 11 79 8
python3 audit-shards.py 14 11 8
python3 audit-coverage.py
```

## Mean-stage cache control

Caching the six-cube Möbius masks and degree coefficients proved
behavior-preserving on a fixed sealed set of 48,136 quotient pins
(chart 7 at twelve corrections, residue zero): both stdout records are
identical. The cached version was not faster in this control (0.494s
versus 0.457s), so it is not used for new exclusions. The patch and exact
control script are included. To repeat it, copy the original quotient
source and include into a temporary build directory, apply the patch to
the include, compile as `bin/mean31-cube-cached`, then run
`bash control-cube-cache.sh 7 12 82 0 8` in the replay workspace.
