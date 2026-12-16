# Independent factorized replay of all sixteen pure charts

This supplemental replay replaces all fifteen uses of the ambient
frontier with the stronger method already shipped in
[the factorized source](../erdos723-tomar-five-pure-exact/factor/PROOF.md).
The same chart identities were checked literally. The archived full
run verifies 30,444 exteriors representing 236,732,544 ambient
presentations, 5,525,310 actual matched gates, and 1,051,544 exact
cached successes or failures. Exactly one presentation passes the
matched gates, the same hard-chart-00 entry 5143 with all-zero
internal decisions. Its 65 local resolutions pass and its
global line multiplicity is four. Thus this independent compact
generation and exhaustion agrees on zero remaining pure cases.

Run the already checked-in factor replay.sh with no chart argument
to cover all sixteen. The positive coordinate certificate
ProjectiveWitness.lean checks 40 distinct normalized four-coordinate
vectors over F3 and literal projective span incidence for each
of the 130 blocks. This certifies the single survivor, not the
entire exhaustive search in Lean. The conditional arc bound stays
four and the projective plane existence question stays open.

To replay the two literal certificates in Lean 4.27.0:

    lean -o CapWitness.olean CapWitness.lean
    LEAN_PATH=. lean ProjectiveWitness.lean
