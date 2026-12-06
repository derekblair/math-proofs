# Row 21: quotient sizes 16, 20 and 21 are excluded

All 938 indexed profiles at these sizes are excluded in the
default projection. The solver ledgers record 151,717 nominal
phase trials, 424 compatible projected signings and zero survivors
of the physical cut test. Quotient sizes 17, 18 and 19 remain open.

Two optional optimizations were used. A smaller bank-prebuild
limit changes only whether and when a complete bank is generated.
Physical support memoization stores only supports that already
failed a cut, with exact equality on the two integers encoding
the support. In three independent comparisons this left the
terminal counts and the synthetic positive unchanged. A prior
spatial-bank file cache is disabled for the fresh replay.

Run `bash replay-rank7-row21-side.sh ledger` to regenerate index
coverage, `verify` for six selected solver checks, or `full` to
rerun all 938. Results are exact external computation, not an
end-to-end Lean proof. The adjacent q15 transcript records four
successful fresh solver checks.
