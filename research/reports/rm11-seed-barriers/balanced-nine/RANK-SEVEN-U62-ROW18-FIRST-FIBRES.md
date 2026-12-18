# Row 18: quotient sizes 6–10 and 20 are excluded

The six groups contain 564 indexed profiles. The affine-period
bound excludes 178 and exact solver runs exclude 386. The
size-20 group produced 817,057 nominal phase trials and 18,212
compatible projected signings, none of which passed the
physical Walsh test. The low groups had no compatible phase.

For the last size-10 profile the exact bank was generated in the
opposite direction: enumerate small spatial supports up to
translation, try all signs modulo the common sign, and retain a
support precisely when one signing has the required Fourier
defect. Spatial translations preserve that defect. This is
the same complete bank as inverse enumeration from the target,
not a heuristic filter. It does not give a new asymptotic bound.

Run `bash replay-rank7-row18-first.sh ledger` to regenerate
coverage, `verify` for selected fresh checks, or `full` for all
386 exact entries. These are computational exclusions, not a
Lean proof and not a complete row-18 exclusion. The accompanying
row-21 transcript records three successful fresh checks of the
last group in that already closed case.
