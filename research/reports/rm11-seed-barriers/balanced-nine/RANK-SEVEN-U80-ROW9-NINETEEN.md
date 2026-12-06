# Row 9: all 640 size-19 profiles excluded

All 640 indexed profiles at quotient size 19 in row 9 are ruled
out. The exact checks recorded 3,066 nominal phase trials,
401 compatible projected signings, and no physical survivor.
Together with earlier batches, this accounts for 7,437 of the
10,218 profiles on row 9. Only quotient sizes 17 and 18 remain
on this row. Row 11 and the full conjecture also remain open.

The optional support filter uses an elementary necessary cut
bound. Every nonzero site of any projected mask accounts for at
least one occupied physical site. Thus neither cut side of that
mask can have more sites than the maximum allowed on that side
of the full 21-point support. The threshold is the integer
floor of (32 minus the absolute short character sum) divided
by two. Removing a support that exceeds this threshold does
not change the final test or omit a physical candidate.

The compact bank stores unique sorted 32-bit masks and a small
16-bit-prefix index. Membership is an exact binary search in
one prefix range. An independent audit compared 842,041
membership and boundary queries with a hash set. The known
synthetic positive control still survives intact. The final
136 indexed profiles used this compact representation.
No asymptotic speedup is claimed.

Run `bash replay-rank7-row9-q19.sh ledger` to regenerate coverage,
`verify` for cold selected replays, or `full` to replay all 640.
This is external exact computation, not an end-to-end Lean proof.
