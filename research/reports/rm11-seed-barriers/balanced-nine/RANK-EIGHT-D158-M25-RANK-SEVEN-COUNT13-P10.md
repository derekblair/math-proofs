# All 31 ten-active-point count-13 slots excluded

This covers the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The normalized chart contains 31 slots with ten active sites and three
inactive corrections. Direct enumeration examines 726,516 signed triples
in the original coordinates. Thirteen slots have no locally feasible
triple. The remaining 18 contain 1,854 feasible triples; the rooted
enumerator independently agrees on all empty/nonempty decisions and
leaves 84 representatives.

The phase and lift pass checks 10,249 shards and 10,454,202 branches.
There are 2,628 pins, with 1,882 direct Walsh controls and an independent
recount of all eligible quotas. Each opposite-side implementation makes
2,886 calls, with zero live pins. The archive verifies per-slot rooted
records, lift seals and final pin banks.

Together with the [six twelve-active exclusions](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P12.md)
and the [34 eleven-active exclusions](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P11.md),
this excludes 71 of 266 count-13 representatives. These are exact external
computations, not Lean proofs or a solution of the full open problem.

Concatenate the archive parts in order and base64-decode. Gzip SHA-256:
`d4c240c29500726eba4eebacd22c8b2a97eb51ea2128b02d5257aec4ead6dcef`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
A fresh replay from the extracted archive passed after resuming at
sealed slots. The [replay receipt](m25-r7-k13-p10-1232-replay.log)
records the successful digest checks.

- [Part 00](m25-r7-k13-p10-1232-part-00)

- [Part 01](m25-r7-k13-p10-1232-part-01)

- [Part 02](m25-r7-k13-p10-1232-part-02)

- [Part 03](m25-r7-k13-p10-1232-part-03)
