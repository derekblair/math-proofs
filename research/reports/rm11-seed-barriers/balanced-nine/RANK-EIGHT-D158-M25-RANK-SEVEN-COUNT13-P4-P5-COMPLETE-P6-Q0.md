# Four- and five-active count-13 cases complete; quota-zero six-active cases excluded

Exact external computation excludes the last 12 four- and five-active
slots and all seven quota-zero six-active slots. The scope is the
rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The 19 slots yield 2,025 rooted representatives, 324,174 canonical
phases, 634,505 lift branches and 18,107 pins. Two phase enumerations
agree on a fixed-row control in each nonempty slot. The audit checks
2,654 direct Walsh transforms and recounts the admissible quotas.
Both opposite-side implementations reject all 30,270 calls each.

This completes all 45 four- and five-active slots with the
[quota-zero](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P4-P5-Q0.md)
and [quota-one and quota-two](RANK-EIGHT-D158-M25-RANK-SEVEN-COUNT13-P4-P5-Q1-Q2.md)
batches. Other six-active quotas remain open.

Concatenate the archive parts and base64-decode. Gzip SHA-256:
`9d6582e707ccbb761d81c067efc5df0a65a4cb633c308ed68408d0fe5ac6a27c`.
Extract and run `bash replay.sh` using Python 3 and a C++20 compiler.
The live exact checks passed; a fresh archive replay is pending.
This is not Lean verification or a solution of the full open problem.

- [Part 00](m25-r7-k13-p4p5-p6q0-1342-part-00)

- [Part 01](m25-r7-k13-p4p5-p6q0-1342-part-01)

- [Part 02](m25-r7-k13-p4p5-p6q0-1342-part-02)

- [Part 03](m25-r7-k13-p4p5-p6q0-1342-part-03)
