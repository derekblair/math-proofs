# Row 18: quotient sizes 12, 18 and 19 are excluded

The three groups contain 2,005 indexed profiles. The affine-period
bound excludes 143; exact runs exclude 1,862. The recorded solver
runs produce 18,472,124 nominal phase trials, 94,164 compatible
projected signings and zero physical survivors.

In the progressive phase variant, generate each complete sign bank
only for the remaining layouts. Drop a layout only when one required
bank is empty for that layout's exact mask. This is an exact early
rejection. In particular, a smaller nominal trial count from this
ordering is not a statement about distinct physical supports.

Run `bash replay-rank7-row18-q12-18-19.sh ledger` to regenerate
coverage, `verify` for selected fresh solver checks, or `full`
to rerun all computational entries. The separate size-11 transcript
records four successful fresh checks. This is not end-to-end Lean.
Row 18 remains open at quotient sizes 13 through 17.
