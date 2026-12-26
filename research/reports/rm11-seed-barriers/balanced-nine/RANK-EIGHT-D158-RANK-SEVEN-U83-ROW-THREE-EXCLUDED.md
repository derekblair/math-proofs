# The u83 short orbit at catalogue row 3 is excluded

This is zero-based catalogue row 3, with unsigned spatial support
`00000000000000010000000100010357` and its only negative sign at
site 6. It cannot occur in the 31-point, minimum-ten, rank-seven
branch of the balanced nine-variable nonlinearity-242 problem.
This is the twelfth of 27 short-orbit exclusions in that branch,
not a solution of the conjecture.

The spatial basis is (1,8,2,4,16,32,64). All four ternary
spectral-zero targets are generated from the signed catalogue.
Their normalized cardinalities are (12,11,11,11), with two target
classes and 36 verified linear actions preserving the necessary
quotient tests. The
[general four-channel reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
supplies the local sign parity and affine-representative rule.

The recorded pass covers 2,198 exact profiles and makes 37,513
final-phase trials. Four larger-dictionary scopes use an
anchor-only variant: enumerate all layouts starting from the
cheapest exact dictionary, test the unsigned quotient bound,
and generate the next dictionaries only on the requested masks.
This changes enumeration order, not admissibility.

Two profiles reach a compatible projected sign:

- At q=18, sizes (17,17,16,16), costs (10,2,0,0), there are
  three projected matches. The translations-only replay makes
  12 final attempts, recovers all three matches and rejects
  every physical lift.
- At q=19, sizes (18,19,19,19), costs (12,0,0,0), the reduced
  solver finds one projected match. The translations-only replay
  makes 24 final attempts and recovers nine projected matches.
  None lifts to a physical support satisfying all unsigned Walsh
  inequalities.

The translations-only replays are necessary here because general
quotient affine symmetries need not preserve the unsigned
constraint at all physical frequencies. Spatial translation
preserves each unsigned Fourier magnitude, and the code tests
all permitted channel permutations on the representatives.

Run `bash replay-rank7-generic-3.sh verify` to regenerate the
profile and symmetry controls, check all recorded scopes and
replay the four large-dictionary scopes and the two physical
checks. This is exact external computation with written
reductions, not end-to-end Lean verification.
