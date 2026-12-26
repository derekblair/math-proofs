# The u95 signed short orbit is excluded

The u95 short orbit with unsigned support mask
`00000000000000010000000340010117` and its lone negative sign at
33 cannot occur in the 31-point, minimum-ten, rank-seven branch of
the balanced nine-variable nonlinearity-242 problem. This is the
fifth orbit excluded, after u107, u104, the first u92, and
[u98](RANK-EIGHT-D158-RANK-SEVEN-U98-ORBIT-EXCLUDED.md).
The other 22 signed short orbits and the conjecture remain open.

The coordinates use basis (6,10,1,2,16,32,64), taking L from the
first two directions. The short's modular Walsh zeros give one
principal target H of size twelve, and three size-seven targets
J,J,J+2. The coordinate control checks these sets from the signed
short data independently. Use the [two-target orbit reduction
described for u98](RANK-EIGHT-D158-RANK-SEVEN-U98-ORBIT-EXCLUDED.md):
a spatial translation and 12 linear actions with compatible frequency
translations preserve the necessary quotient tests and the normalized
singleton sign constraint. The control checks the whole H and J sets,
the unsigned short quotient spectrum and the modulation condition.
The local omission/extra congruence and ternary fibre facts are
already kernel-checked in the earlier files.

Rank seven requires q≥6. There are no cost profiles at q=6 through
10. For q=11 through 21, the exact counts are
2, 27, 45, 105, 258, 355, 486, 357, 137, 15, and 7.
The recorded run covers all 1,794 profiles. It derives the final
singleton phase after choosing the first three, checks the projected
unsigned coefficient cap, and enumerates any residual signs outside
the singleton core. The 21,200 final-phase trials have no compatible
signing. Each ledger keeps the case parameters and counts. For
larger intermediate dictionaries, the memory-bounded solver tests
the requested support mask in the forward direction instead of
retaining all inverse spectral phases.

Run `bash replay-u95-orbit.sh verify` to regenerate the coordinate,
symmetry, histogram and case controls, and verify every recorded
profile key and total. Full mode runs the bounded solver for every
scope. The result is external exact computation with written
reductions, not an end-to-end Lean verification.

Separately, `u98-fresh-bounded.log` records a second full run of all
2,222 u98 profiles, using the memory-bounded third-dictionary choice
and three concurrent workers. It did not find a compatible signing.
