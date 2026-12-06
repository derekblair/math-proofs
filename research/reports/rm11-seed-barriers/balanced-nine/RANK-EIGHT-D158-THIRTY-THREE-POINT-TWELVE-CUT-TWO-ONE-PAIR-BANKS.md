# No one-collapsed-pair survivor in two 33-point twelve-cut banks

This extends the [four fixed-pin verification](RANK-EIGHT-D158-THIRTY-THREE-POINT-TWELVE-CUT-FOUR-ONE-PAIR-PINS.md) for the weight-136, rank-eight, distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). It does not close the twelve-cut, either complete short row, or the full problem.

Run the integrated ordinary mean screen and exact signed lift filter at the global collapsed-pair count one on every recorded orbit row of chart 478 (3 local corrections, weight 75) and chart 481 (4 local corrections, weight 78). For every relaxed candidate the scoped modular lift test either rejects or abstains. Abstentions are not rejections.

- Chart 478 has 229 orbit rows. Of these, 98 pass the preliminary budget screen and reach the exact mean test. None survives.
- Chart 481 has 3,160 orbit rows, 1,340 actual mean tests, and no survivor.

These are the terminal counts across all 16 and 32 shards respectively; each orbit row is assigned once. They cover only the one-pair tests for the two supplied orbit banks.

See the [terminal audit](w136-m33-min12-p1-banks-0653-terminal.log). Concatenate [part 0](w136-m33-min12-p1-banks-0653-part-0.b64) and [part 1](w136-m33-min12-p1-banks-0653-part-1.b64), decode the base64, and unpack the gzip archive. Its compressed SHA-256 is `c2deb994c5fbe30df457f19b7d9059b3ce5ba2a656ac11d25d2a8ae43e26a7df`. Run `bash replay.sh` with a C++20 compiler and Python 3. It starts from the included base rows and frozen orbit banks, not from unsigned problem intake. The archive allows a fresh replay of the exact mean tests; no second full run or Lean certification is claimed.
