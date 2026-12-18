# Row 11: 2,106 profiles excluded

Row 11 of the rank-seven, 31-point, minimum-ten branch of
[Lou, Xu and Wang's nine-variable problem](https://arxiv.org/html/2610.17897v2#S4)
has 17,980 indexed profiles. Exact computation excludes all 2,106
profiles with at most 13 quotient fibres. There are no profiles with
six, seven or eight fibres. Of the 2,106, the affine support bound
excludes 75 and the exact solver excludes the other 2,031. No
compatible projected signing or physical survivor was found.

This is a partial result, not an end-to-end Lean proof. Larger fibre
sizes on row 11, the remaining sizes on row 9, and the original
conjecture remain open.

The second, third and fourth frequency targets are affinely equivalent:
there are 32 affine maps from the second target to each of those three.
The first target has 192 affine automorphisms and belongs to a
different class. Exact enumeration verifies the two classes, and the
solver checks the explicit maps and their duals before reusing the
single-channel support banks. No permutation or merging of full
physical profiles is assumed. The support cache is optional; fresh
selected replays use cold state.

Run `bash replay-rank7-row11-first.sh ledger` for regenerated coverage,
`verify` for selected cold replays, or `full` to rerun the whole band.
