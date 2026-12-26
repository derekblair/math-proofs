# Quota-zero seven-active count-13 cases complete

Exact external computation excludes the last quota-zero seven-active
slot and five further quota-one six-active slots in the rank-seven
short side of the 25-point minimum-cut-eight, affine-rank-eight,
weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

These six slots give 3,268 rooted representatives, 304,585 canonical
phases, 538,362 lift branches and 34,626 local pins. Independent audits
check 1,536 direct Walsh transforms and recount all admissible quotas.
Both opposite-side implementations reject all 41,670 calls each.
The [previous batch](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P7-Q0-FIRST.md)
covers the other five quota-zero seven-active slots.

The live search used the reference phase checker for cached work
and the [table checker](RANK-EIGHT-D158-M25-DUAL-QUADRATIC-TABLE.md) for
the continuation. The archive uses the original reference checker
for regeneration and checks the recorded hashes.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`3ccccb71c91f184c6155952b17c96287b059a0ebea4819456745e81f8b534ee3`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live exact audits passed; fresh reference replay is pending.
This is not Lean verification or a solution of the full open problem.

- [Part 00](m25-r7-k13-p6p7-second-1412-part-00)

- [Part 01](m25-r7-k13-p6p7-second-1412-part-01)

- [Part 02](m25-r7-k13-p6p7-second-1412-part-02)

- [Part 03](m25-r7-k13-p6p7-second-1412-part-03)
