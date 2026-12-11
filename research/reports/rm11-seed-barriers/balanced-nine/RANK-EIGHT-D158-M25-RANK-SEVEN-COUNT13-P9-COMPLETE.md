# All 42 nine-active-point count-13 slots excluded

Exact external computation excludes the final four nine-active slots in
the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

This batch covers 42 rooted representatives, 7,833 shards and
7,997,632 lift branches. The audit extracts 6,815 pins and directly
checks 969 Walsh transforms. Both opposite-side implementations
reject all 8,126 admissible quota calls. The four batch selections
partition the 38 nonempty rooted banks without duplicates; the
other four slots have no locally feasible signed quartet.

See the [first](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P9-FIRST.md),
[second](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P9-SECOND.md) and
[third](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P9-THIRD.md) batch reports
for the other cases. This is exact external computation, not Lean
verification or a solution of the full open problem.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`e285c16d21ff140693718d1a79539ff85d0bb9828a9462c169240ae16322021d`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live checks passed; a fresh archive replay is pending.

- [Part 00](m25-r7-k13-p9-final-1332-part-00)

- [Part 01](m25-r7-k13-p9-final-1332-part-01)

- [Part 02](m25-r7-k13-p9-final-1332-part-02)
