# The second u92 signed short orbit is excluded

This u92 is the catalogue row with unsigned mask
`00000000000000810200000100010117` and a single negative sign at site 57. Its negative-site
mask is `00000000000000000200000000000000`.
It is not the [first u92 orbit](RANK-EIGHT-D158-RANK-SEVEN-U92-ORBIT-EXCLUDED.md).
The calculation excludes this orbit in the 31-point, minimum-ten,
rank-seven branch of the balanced nine-variable nonlinearity-242
problem. Together with u107, u104, the first u92, u98 and u95, this
gives six excluded orbits of 27. It is not a solution of the conjecture.

Use spatial basis (6,66,1,2,8,16,32), the first two directions
spanning L. In these coordinates the short sites are
0,4,8,9,10,15,16,32,64,116. The targets from the signed ternary Walsh
zeros are one size-six target H, and three size-ten targets
J,J,J+2. The direct coordinate control verifies all of these identities
against the signed catalogue entry.

As in the [u98 analysis](RANK-EIGHT-D158-RANK-SEVEN-U98-ORBIT-EXCLUDED.md),
the two target families have a shared linear change, individual frequency
translations and a compatible shift condition on the singleton signs.
There are 48 verified compatible linear actions; spatial translations
are also available. They preserve the necessary unsigned quotient
constraint, the inverse support sizes and the defect profile.
The four-channel size and sign facts and the Walsh support congruence
are supplied by the earlier Lean files.

For q=6 through 21, the counts of exact cost profiles are
2,2,5,6,7,14,55,206,441,571,693,371,104,56,48,7.
The solver formed the 2,588 necessary support-and-sign joins and made
8,971 final-phase trials, with no compatible signing. The recorded
phase logs are checked against the case generator by
`bash replay-u92b-orbit.sh verify`, which also regenerates the coordinate,
symmetry and spectrum-size controls. Full mode runs the bounded solver
for each profile. This is external exact computation, not an end-to-end
Lean verification.
