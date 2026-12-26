# Chart 38 excluded at eleven corrections

Walsh weight 91. The eight left-XOR residues counted 46,455,331,895
ordered budget pairs, zero mean tests and zero survivors. All eight
sealed provenance and replay block audits passed independently.

This is a new correction budget for chart 38, separate from the
nine-correction implementation control. It brings the minimum-eleven
branch to 57 of 167 exact external exclusions. It is not a Lean
certificate for the exclusion or a result for the full problem.

Run: bash run-sharded-durable.sh 38 11 91 8 m31-phase-table
Audit: python3 audit-shards.py 38 11 8 m31-phase-table

## Three-plane check with many retained pins

On chart 31 k10 residue 0 of 8, using the same flags and compiler
settings and reversing the previous run order, the three-plane
variant again reproduced the baseline output byte for byte,
including all retained pins and rejection counters. Wall seconds
were 12.846 (variant) versus 13.606 (baseline). This is a second
positive check on a different chart, not a broad timing study or
an asymptotic improvement. The production exclusions here still
use the original phase-table variant.
