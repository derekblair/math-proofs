# The u77 short orbit at catalogue row 14 is excluded

This is an exclusion inside the 31-point, minimum-ten, rank-seven
branch of the balanced nine-variable nonlinearity-242 question.
The zero-based row 14 short support is
`00000000000000010000000340010117`, with negative signs at 30 and 33.
The result concerns this signed orbit, not all weight-77 spectra.

The basis (6,10,1,2,16,32,64) gives four ternary zero targets of
sizes (12,13,13,13), two normalized target classes, and twelve
compatible linear actions. The
[general projection reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
uses signed phases on these targets and unsigned Walsh cuts on the
physical long support.

The attached ledgers give one terminal exact record for each of
the 4,878 projected cost profiles: 356,902 phase trials and 641
compatible representatives in 50 scopes. For every compatible phase match
in a quotient representative, the lift tests the induced map for
each allowed linear action and all permitted channel placements.
No physical support survives. The late-join variant postpones
large signed dictionaries until the unsigned layout filter has
identified the relevant supports, then applies the same full lift.

Run `bash replay-rank7-generic-14.sh verify` to regenerate the
scope and run every exceptional join and every positive projection
through the physical lift. The `full` option additionally reruns
every ordinary zero-match join. Neither this orbit exclusion nor
the original problem is verified end to end in Lean.
