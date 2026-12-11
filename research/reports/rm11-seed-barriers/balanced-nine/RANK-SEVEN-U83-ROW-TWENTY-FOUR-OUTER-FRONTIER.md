# An alternate plane removes the outer row-24 cases

For the 31-point, minimum-ten, rank-seven branch of the balanced
nine-variable nonlinearity-242 problem, the signed short orbit at
zero-based row 24 has an alternate two-plane with basis vectors 1
and 2. Its four normalized spectral targets have sizes
(9,16,4,16). There are 144 compatible linear actions. The
[general signed projection reduction](RANK-EIGHT-D158-RANK-SEVEN-U89-U86-ORBIT-EXCLUSIONS.md)
applies with this configuration's specific masks and phase twist.

The full cost-profile list on this plane has 8,744 scopes, compared
with 24,645 on the earlier plane. For quotient cardinalities
q from 6 through 9 or from 15 through 21, all 3,023 cost profiles are
covered by the attached exact ledger. Across 86,461 final phase
trials none had a compatible projected signing, so no lifting was
needed in these ranges. The five middle cardinalities 10 through
14 are not covered by this report. This is not a new whole-orbit
exclusion, nor is it verified end to end in Lean.

Run `bash replay-rank7-row24-frontier.sh verify` to regenerate the
configuration, histogram and covered scope and verify the recorded
ledger. Run with `full` to replay all covered profiles afresh.

An independent [unprojected integer model](rank7-direct-signed-milp.py)
used 128 physical signs, unsigned cut inequalities and exact
modulo-three residue equations with a total defect bound of 12.
The 45-second experiment stopped at the time limit without a
candidate. It contributes no exclusion, and solver status is not
treated as a proof certificate.
