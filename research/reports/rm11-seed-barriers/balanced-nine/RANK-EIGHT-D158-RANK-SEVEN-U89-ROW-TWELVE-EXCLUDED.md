# The u89 short orbit at catalogue row 12 is excluded

Zero-based catalogue row 12 has unsigned short support mask
`00000000000000010000000340010117` and a single negative sign at 30.
It cannot occur in the 31-point, minimum-ten, rank-seven branch of
the balanced nine-variable nonlinearity-242 problem. The exclusion
is only for this signed orbit, not for all entries of spectral
weight 89 or the full conjecture.

The spatial basis (6,10,1,2,16,32,64) gives four ternary spectral-zero
targets of sizes (9,10,10,10) with two normalized target classes.
The generator verifies the catalogue transformation, and finds
12 compatible affine actions preserving the required quotient
and singleton-phase constraints. The
[general projection reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
and the shared Lean-checked Walsh congruence and four-channel local
facts provide the necessary conditions.

All 1,214 admissible projected cost profiles were covered. The
external exact solver made 21,394 final-phase trials and found no
compatible signing. The exact record is split across two ledgers.
Run `bash replay-rank7-generic-12.sh verify` to regenerate the
coordinate, symmetry, histogram and profile controls and validate
the recorded coverage. Full mode runs every exact profile afresh.
The search is not verified end to end in Lean.
