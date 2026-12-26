# Row 18: quotient sizes 13, 15 and 16 are excluded

These three groups account for 4,928 indexed profiles. The
affine-period bound excludes 16; exact solver runs exclude
the other 4,912. The recorded runs had 10,076,643 nominal
phase trials, 99,185 compatible projected signings, and no
physical survivor. Two quotient sizes, 14 and 17, remain.

The ledger records the complete profile, solver and channel
order. Run `bash replay-rank7-row18-q13-15-16.sh ledger` to
regenerate coverage, `verify` for selected checks, or `full`
to rerun the exact solver entries. The two added transcripts
record four successful fresh runs at size 13 and thirteen at
sizes 12, 18 and 19. None is a complete Lean proof.
