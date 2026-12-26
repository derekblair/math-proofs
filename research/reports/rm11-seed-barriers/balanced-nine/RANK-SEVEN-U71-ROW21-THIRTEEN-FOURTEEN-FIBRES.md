# Row 21: quotient sizes 13 and 14 are excluded

The regenerated default-projection index gives 510 profiles at
size 13 and 1,082 at size 14. One is ruled out by the affine bound;
exact solver runs rule out the other 1,591. The selected runs
record 4,314 phase trials, zero compatible projected signings and
zero physical survivors.

The ledger records the exact channel order for each forced-order
run. Run `bash replay-rank7-row21-q13-14.sh ledger` to regenerate
coverage, `verify` for selected fresh solver checks, or `full`
to replay every computational entry. Row 21 remains open at
quotient sizes 15 through 21; this is not a Lean proof.
