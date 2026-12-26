# Chart 87 exact exclusion

All eight residues of the Walsh-weight-73 partition at 11 corrections
completed. There were 53,889,345,325 nominal ordered pairs and 4,712,837
physical mean calls, with zero survivors. All provenance and block
audits passed. An independent quota recount recovered the same
per-residue call counts from 4,365,735 emitted pins.

Replay with `bash run-sharded-durable.sh 87 11 73 8 m31-right-three-planes`.
The ledger reaches at least 128 of 167 exact external exclusions in
this branch, not a Lean certificate or a solution of the full problem.
Chart 21 residues 26 through 28 also passed their separate audits.

## Cross-residue duplication control

Using the existing exact signed-orbit key algorithm on the first
sealed block of each chart 87 residue gave 65,536 keys within their
individual residues, but 58,809 distinct keys in the union. Thus
6,727 entries (10.26%) repeated across these selected blocks. This
deterministic sample is not random or a full census, and it does not
estimate total wall-clock savings. No replay was suppressed based on
this result. A possible follow-up is to preserve global orbit keys
only for verified equivalent inputs before the mean stage.
