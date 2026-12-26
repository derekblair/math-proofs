# The all-positive u77 short orbit at catalogue row 5 is excluded

This concerns the 31-point, minimum-ten, rank-seven branch of the
balanced nine-variable nonlinearity-242 problem. Zero-based row 5
has short support `00000000000000010000000100034117` with all signs
positive. It is not row 14, the distinct u77 short orbit previously
excluded.

The basis (1,16,2,4,8,32,64) yields four ternary zero targets of
sizes (9,14,14,14), two normalized target classes, and 48
compatible linear actions. The [general signed projection reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md) applies with
this orbit's phase twist.

All 9,559 cost profiles have exact terminal records. The arithmetic
search tried 95,432 final phases and found no compatible projected
signing. Eight cases used the memory-bounded late-lift route, for
which the phase-match count was also zero. This concludes only
the stated orbit; it does not settle the full rank-seven branch
or the conjecture.

Run `bash replay-rank7-generic-5.sh verify` to regenerate all
profiles, check ledger coverage and freshly run the eight late joins.
`full` also reruns the remaining joins. This is exact external
computation, not an end-to-end Lean proof.
