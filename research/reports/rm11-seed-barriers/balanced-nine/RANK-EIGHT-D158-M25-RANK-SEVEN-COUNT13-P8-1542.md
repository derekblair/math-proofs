# The eight-active count-13 slot 2-8-1-67-1 is excluded

This exact computation covers part of the rank-seven short side of the
25-point minimum-cut-eight, affine-rank-eight, weight-136, half-distance-158
branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The slot has 134 rooted representatives. The audit covered 30,957 shards and
31,632,240 lift branches. It yielded 9,902 pins and verified 256 with a
direct Walsh transform. Both opposite-side implementations rejected all
9,902 quota calls.

The [updated ledger](m25-r7-k13-coverage-1542.tsv) records 229 of 266 exact
exclusions; two of the 27 eight-active slots remain. This is an exact
computational subcase, not Lean verification or a resolution of the stated
problem. The live audit passed; a fresh reference archive replay is pending.

Concatenate the numbered parts, base64-decode, and compare the gzip SHA-256:
`891a5287862a50e167d451a10e9d298eb810a4630b9bc04d4042c220c1a080ad`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.

- [m25-r7-p8-1542-part-00](m25-r7-p8-1542-part-00)
- [m25-r7-p8-1542-part-01](m25-r7-p8-1542-part-01)
- [m25-r7-p8-1542-part-02](m25-r7-p8-1542-part-02)
