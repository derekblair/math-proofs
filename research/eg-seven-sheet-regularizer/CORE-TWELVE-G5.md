# At most eleven full matching orbits for the gain-five starter

For the gain-(1,1,5) 238-vertex starter of CORE-THIRTEEN.md, no
twelve-orbit partial matching can avoid all of C4, C8, C16 and C32.
Accordingly any target-free cubic completion has at most eleven full
orbits and at least **28 individual matching edges outside full
orbits**. At least four distinct orbits of every deck-invariant
reference must lose at least one matching edge. This does not
assert that eleven intact orbits are possible, or establish the
same stronger bound for gain (1,1,3).

The seed-free anchored search exhausts 169,571 nodes and emits
166,243 distinct literal support certificates. Those certificates
are independently validated on the actual lifted graph (9,707 at C8;
30,534 at C16; 126,002 at C32). Static matching exhaustion using only
the certified supports plus the existing 1,842 unary and 448,027
binary primitive exclusions takes 130,865 nodes. Run
`bash replay_core12_g5.sh` alongside the CORE-THIRTEEN.md files
and the dependencies named there. The replay does not require a
large checked-in certificate; it reconstructs it in a temporary
directory before validating and exhausting independently.
