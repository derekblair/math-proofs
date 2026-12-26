# First 13 eight-active-point count-13 slots excluded

The normalized 27-slot chart is part of the rank-seven short side of
the 25-point minimum-cut-eight, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

A separate direct enumeration checks 45,174,304 signed five-point
choices in the original coordinates across five empty slots and
confirms all five rooted emptiness decisions. The other 22 slots
have 1,199 rooted representatives. This batch audits the first
eight nonempty slots, with 46 representatives, 15,582 shards
and 15,935,980 lift branches. The audit extracts 900 pins,
checks 832 by direct Walsh transform, and recounts all admissible
quotas. Both opposite-side implementations reject all 900 calls.

This leaves 14 eight-active slots unreported. Together with the
[latest active-side exclusions](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P4-P5-COMPLETE-P6-Q0.md)
and the earlier branches, 194 of 266 count-13 representatives are
excluded by exact external computation. No Lean proof or solution of
the full open problem is claimed.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`438fb321b5f79684d665f80f9ad7d9ee91128202512bcf262f0c26abbc041119`.
Extract and run `bash replay.sh` using Python 3 and a C++20 compiler.
The live checks passed; a fresh archive replay is pending.

- [Part 00](m25-r7-k13-p8-first-1342-part-00)

- [Part 01](m25-r7-k13-p8-first-1342-part-01)

- [Part 02](m25-r7-k13-p8-first-1342-part-02)
