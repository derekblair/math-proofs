# A checked Walsh-support implication

Min11RadicalShift.character_wrong_half proves cancellation of a
finite Walsh sum when a permutation of the evaluation domain shifts
the quadratic phase and the linear character by different bits.
The proof reindexes the integer sum and shows it equals its negative.

In the search, the permutation is translation by the computed radical
vector. The lemma assumes the permutation and both constant-shift
identities, so the link from the C++ elimination routine to those
premises remains to be formalized. This proves vanishing on the wrong
half, not nonvanishing or magnitude on the supported half.

Lean 4.34.1 with --trust=0 -DwarningAsError=true passed; axioms printed
for the main theorem are propext and Quot.sound.
