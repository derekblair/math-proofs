# Three more eight-active-point count-13 slots excluded

The exact external checks cover three more slots in the rank-seven
short side of the 25-point minimum-cut-eight, affine-rank-eight,
weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

This batch checks 86 rooted representatives, 19,206 shards and
19,624,433 lift branches, with 2,918 local pins. The audit evaluates
768 direct Walsh controls and independently recounts eligibility.
Both opposite-side implementations reject all 5,540 calls per mode.

The [first batch](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P8-FIRST.md)
and this one exclude 16 of 27 eight-active slots. Including the
[latest seven-active batch](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P7-Q0-FIRST.md)
and earlier work, 202 of 266 count-13 representatives are excluded.
This is exact external computation, not Lean verification or a solution
of the full open problem.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`6f5d1fee6e9ea2461f53a849440da4575055798a6d4f65e4c4a66c54a2dcd198`.
Extract and run `bash replay.sh` using Python 3 and a C++20 compiler.
The live checks passed; a fresh archive replay is pending.

- [Part 00](m25-r7-k13-p8-second-1402-part-00)

- [Part 01](m25-r7-k13-p8-second-1402-part-01)

- [Part 02](m25-r7-k13-p8-second-1402-part-02)
