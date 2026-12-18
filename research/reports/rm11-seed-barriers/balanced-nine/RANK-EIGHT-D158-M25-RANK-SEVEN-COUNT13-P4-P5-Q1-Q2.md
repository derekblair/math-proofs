# Twenty-two more four- and five-active count-13 slots excluded

Exact external computation excludes all 14 quota-one slots and eight
of the nine quota-two slots with four or five active sites in the
rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The outstanding quota-two slot is `2-5-2-79-0`.

These slots yield 2,016 rooted representatives, 207,541 canonical
phases, 420,605 lift branches and 86,932 pins. The two phase
enumerations agree on a fixed-row control in each nonempty slot.
The independent audit checks 4,728 direct Walsh transforms and recounts
all admissible quotas. Each opposite-side implementation rejects all
101,932 calls, with zero live pins.

Together with the [quota-zero exclusions](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P4-P5-Q0.md)
and the [completed nine-active case](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P9-COMPLETE.md),
162 of 266 count-13 representatives are excluded in the full ledger
of batches so far. This is exact external computation, not Lean
verification or a solution of the full open problem.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`b81f7ba8aabd90e8f77f0c11a4853c92af96d02f491607e691a8b81807b79849`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live checks passed; a fresh archive replay is pending.

- [Part 00](m25-r7-k13-p4p5-q1q2-1332-part-00)

- [Part 01](m25-r7-k13-p4p5-q1q2-1332-part-01)

- [Part 02](m25-r7-k13-p4p5-q1q2-1332-part-02)

- [Part 03](m25-r7-k13-p4p5-q1q2-1332-part-03)
