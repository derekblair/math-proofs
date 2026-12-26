# The all-positive u92 orbit at catalogue row 15 is excluded

This result concerns the 31-point, minimum-ten, rank-seven branch
of the balanced nine-variable nonlinearity-242 question. The
zero-based catalogue row 15 has short support
`00000000000000010000008108010117`, with all signs positive.
This exclusion does not settle the whole conjecture.

In the spatial basis (1,14,2,4,16,32,64), the four ternary
spectral-zero targets have sizes (11,7,11,7). There are three
normalized target classes and eight compatible linear actions.
The [general reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
applies with the short support and phase twist from this row.

All 5,808 projected cost profiles were covered, with 41,695
final-phase trials. Exactly four projected phase matches survived,
all in profile q=19 with zero-based index 229. An exact lift across
every compatible action and physical channel placement gave zero
physical survivors. The final four difficult profiles were rerun
with two exact implementations. The second performs an additional
necessary support-membership test in the second cheap channel
before the unsigned Walsh test; it agrees on all four phase counts.

Run `bash replay-rank7-generic-15.sh verify` to regenerate the
coordinates and profiles, check ledger coverage, rerun the four
difficult profiles both ways, and rerun the physical lift. The
`full` option also reruns every other exact profile. The orbit
exclusion is not verified end to end in Lean.
