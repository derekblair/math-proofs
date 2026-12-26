# Rank-seven row 21 is excluded by exact computation

All 5,051 indexed profiles of this signed short orbit are excluded
in the default projection. The earlier ledgers cover quotient sizes
[8–11](RANK-SEVEN-U71-ROW21-LOW-FIBRES.md),
[12](RANK-SEVEN-U71-ROW21-TWELVE-FIBRES.md),
[13–14](RANK-SEVEN-U71-ROW21-THIRTEEN-FOURTEEN-FIBRES.md),
[15](RANK-SEVEN-U71-ROW21-FIFTEEN-FIBRES.md),
[16, 20, 21](RANK-SEVEN-U71-ROW21-SIDE-FIBRES.md), and
[17](RANK-SEVEN-U71-ROW21-SEVENTEEN-FIBRES.md).
Their 4,595 profiles and the final 456 profiles at sizes 18 and
19 exhaust the index. The last group records 910,798 nominal
phase trials, 875 compatible projected signings and zero physical
survivors.

Translating a spatial support multiplies its Fourier transform
by a nonzero character. It therefore preserves the spectral
support, and the distance from the target. The finishing solver
can enumerate signs on one translation representative and
transport them back, restoring the global-sign convention at the
first occupied site. Ten exact differential controls, including
a synthetic positive, reproduced the terminal counts and emitted
physical supports. The final size-18 profile with weights
(17,17,16,16) and defects (7,3,1,1) independently completed using
a different exact solver order; both lifts rejected all 18 compatible
projected signings.

Run `bash replay-rank7-row21-q18-19.sh ledger` to regenerate
coverage, `verify` for selected fresh checks, or `full` to
rerun all 456 solver entries. There is no end-to-end Lean proof
here. Three signed short orbits remain in the rank-seven
minimum-ten branch, and the original problem is still open.
