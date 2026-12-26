# A 33-point twelve-cut needs at least eight local corrections

This excludes seven local corrections in the weight-136, rank-eight, half-distance-158, 33-point, minimum-cut-twelve reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). Together with the [six-correction result](RANK-EIGHT-D158-THIRTY-THREE-POINTS-TWELVE-CUT-AT-LEAST-SEVEN-LOCAL-CORRECTIONS.md), it leaves eight or more. This does not exclude the minimum cut or solve the original problem.

The 232 moment-admissible short charts use the strict centered-zero pin condition. The first 230 charts contribute 306,283 oriented orbit rows and 491,363 opposite tests, none surviving. The two remaining local banks can be generated with a three-site left prefix and four-site right suffix, which lowers the stored half size. In either split, each orbit has a lexicographically least support; every prefix of that support passes the stabilizer comparison. On charts 285 and 473 the independently canonicalized key sets were byte-identical for both splits, covering 108 and 7,528 representatives, respectively.

| Chart | Oriented rows | Opposite tests | First budget flags | Second budget flags | Final flags |
| -: | -: | -: | -: | -: | -: |
| 330 | 11,092 | 28,396 | 1,032 | 4 | 0 |
| 478 | 214,071 | 408,824 | 936 | 10 | 0 |

Each index shard records unfinished tests by exact pin and collapsed-pair count. A longer pass runs every flagged test, then the final pass runs all 14 still-flagged tests. No selected row ever survives to a possible opposite mean after a completed test. No timed-out, killed or incomplete process is used as an exclusion.

The final two charts use the preceding exact indexed mean solver, with an additional blank-support screen. In the opposite off-phase spatial half, all centered zeros and ordinary pins force the odd support except for known or still-unplaced blank positions. The integer Walsh difference is a multiple of four. Its value at zero forces even odd-support size, and its difference between zero and a basis frequency is twice the sum on that coordinate half. Those sums must all be even, so the odd-support XOR vanishes. The degree-two coefficients refine the blank locations. [Lean 4.34.1](WalshModFour.lean) verifies the linear congruence; the full census and exclusion are external exact checks.

The [terminal audit](w136-m33-k7-complete-terminal.log) records coverage. Concatenate source and records parts [1](w136-m33-k7-all-part-00.b64), [2](w136-m33-k7-all-part-01.b64), [3](w136-m33-k7-all-part-02.b64), [4](w136-m33-k7-all-part-03.b64), [5](w136-m33-k7-all-part-04.b64), [6](w136-m33-k7-all-part-05.b64), decode base64, and verify gzip SHA-256 `379cfc1803c79b17becf1ef989abd75d1fd22c1b75b269816923fcdd79142574`. Extract and run `python3 verify-all.py` to verify the recorded coverage and all handoffs. Run `JOBS=4 bash replay-one.sh 330` or `JOBS=4 bash replay-one.sh 478` for an independent source replay of a final chart without the short time budgets; the same script accepts any of the other chart IDs.
