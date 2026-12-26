# Rank-seven row 19 is excluded by exact computation

All 3,421 indexed profiles of this signed short orbit are excluded.
The earlier ledgers cover sizes [7, 8, 20, 21](RANK-SEVEN-U68-ROW19-OUTER.md),
[9, 18, 19](RANK-SEVEN-U68-ROW19-ADDITIONAL-FIBRES.md),
[10](RANK-SEVEN-U68-ROW19-TEN-FIBRES.md), and
[17](RANK-SEVEN-U68-ROW19-SEVENTEEN-FIBRES.md).
Their 446 profiles plus the 2,975 profiles at sizes 11 through 16
exhaust the regenerated index. The last group includes 109 affine
exclusions and 2,866 exact solver entries. In that group, 130,320
compatible projected signings across 12,792,000 nominal trials
produced no physical survivor.

The five final exclusions use explicit channel orderings, which
change search order, not the admissible assignments. The four-bank
shortcut now has the [full-membership guard](RANK-SEVEN-FOUR-BANK-FULL-MEMBERSHIP-GUARD.md).
All solver runs used for the ledgers exited successfully. Log counts
are phase trials, not distinct physical supports.

Run `bash replay-rank7-row19-middle.sh ledger` to regenerate the
index and affine skips, `verify` to also rerun the final five cases,
or `full` to replay all 2,866 exact solver entries. This is not an
end-to-end Lean proof. Four signed short orbits remain in the
rank-seven minimum-ten branch; the original problem is open.
