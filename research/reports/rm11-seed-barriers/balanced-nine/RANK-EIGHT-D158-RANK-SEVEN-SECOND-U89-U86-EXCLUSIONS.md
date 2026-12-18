# Two further signed short orbits are excluded

In the 31-point, minimum-ten, rank-seven branch of the balanced
nine-variable nonlinearity-242 problem, the following two catalogue rows
cannot occur. They have identical unsigned short support
`00000000000000010000000100038117` but different signs:

- **u89, zero-based row 8:** all signs positive.
- **u86, zero-based row 10:** the sign at original site 17 is negative.

This brings the branch to ten of 27 signed short orbits excluded.
The other orbits and the full conjecture remain open.

## Shared four-channel analysis

Both use spatial basis (6,10,1,2,16,32,64), taking the first two
directions as L. The generator reads the fixed catalogue masks,
reconstructs the four ternary spectral-zero targets, and normalizes
each by a translation. The targets have sizes (9,10,10,10) for
row 8 and (12,10,10,10) for row 10. They have respectively 16 and
8 verified compatible linear actions in the projected problem.
See the [general four-channel reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
for the symmetry and normalized singleton sign condition.

The profile generator admits 5,051 exact cost profiles for row 8
and 5,206 for row 10. The general solver finished 5,050 and 5,204
respectively, with 25,079 and 92,184 final-phase trials and no
compatible signing. The complete recorded ledgers omit only the
three profiles handled below. The recorded counts here are not
counts of complete Boolean functions.

## Three specialized exact joins

The exceptional fibre types for each remaining profile are forced
by its inverse sizes and total physical mass 21. These checks first
bound the unsigned quotient coefficient, then join signs on the
common singleton fibres. They use only necessary conditions, so
zero matches is sufficient.

1. **u89, q=19, sizes (18,19,19,19), costs (0,4,4,4).**
   There is a single triple fibre active in the three peripheral
   channels. The clean principal spatial mask G is contained in
   their common mask F=G+one site. Enumerate the 32 possible clean
   masks before symmetry reduction, then retain the possible
   extensions using the unsigned quotient cutoff. Seven extensions
   survive. Compare the three peripheral phases and the clean
   principal phase with pairwise XORs over G. The two final trials
   fail the required parity.
2. **u86, q=18, sizes (18,17,17,17), all costs three.**
   The exceptional fibre is a quartet with only the principal
   channel active. The common peripheral mask G has weight 17
   and the principal F is G+one site. The angular test keeps
   3,833 layouts. Filter the principal spectral dictionary to the
   requested extensions and compare projected signs over G. The
   48 final trials have no match.
3. **u86, q=19, sizes (18,18,18,18), costs (3,5,2,2).**
   The two doubles each use a different pair of channels, so the
   two spatial masks F,G have intersection of size 17. Either
   the cheap cost-two channels share G, or split between the
   masks. Generate the candidates from the cheap pair dictionary
   and handle both possibilities; the first allowance has
   47,804 unsigned layouts and the split allowance has 215.
   Filter the expensive dictionaries to these masks and compare
   the two sign XORs on the intersection. All 415 final phase
   tests fail.

Run `bash replay-rank7-generic-8-10.sh verify` to regenerate the
coordinate, target, symmetry and case controls, verify complete
record coverage, and rerun the three specialized joins. Full mode
also runs the generic profiles. These are exact external checks
with written reductions, not end-to-end Lean proofs of the orbits
or the original conjecture.
