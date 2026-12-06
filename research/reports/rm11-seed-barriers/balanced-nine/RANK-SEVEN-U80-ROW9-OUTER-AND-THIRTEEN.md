# Row 9: 862 profiles excluded

Row 9 of the rank-seven, 31-point, minimum-ten branch of
[Lou, Xu and Wang's problem](https://arxiv.org/html/2610.17897v2#S4)
has 10,218 indexed profiles. Exact computation rules out all 862
profiles at quotient sizes 6 through 10, 13 and 21. This is a
partial exclusion, not an end-to-end Lean proof. The other quotient
sizes and row 11 remain open in this branch.

There are no profiles at sizes 6, 7 or 8. The exact counts at sizes
9, 10, 13 and 21 are 1, 67, 724 and 70 respectively. Twelve size-10
profiles are eliminated by the affine support bound. At size 21,
493 nominal phase trials yielded 88 compatible projected signings
and zero physical survivors. At the other covered sizes there
were no compatible signings, including all 724 size-13 profiles.

## A shared support bank

The four frequency targets have size 12. They are distinct but
affinely equivalent. The exact basis-image enumeration in
`rank7-row9-affine-targets.py` finds eight affine maps from the first
target onto each target, including eight automorphisms of the first.
The solver uses one explicit map per target, and checks its image
and dual bijection before using it.

If the frequency map is y -> M y + b, its inverse Walsh transform
takes the spatial support by x -> M^(-transpose) x. The additive
shift b multiplies spatial signs by a character and preserves the
support. The frequency map is a bijection, so it preserves insertions
and deletions relative to the matching target individually and
preserves the asymmetric defect. Therefore for each (weight, defect)
one exact support bank suffices before translating it to each of
the four coordinate systems. This only shares single-channel banks.
It does not identify full profiles, exchange channels, or relax the
final coupled sign and physical checks. An independent enumeration
compares 396 complete support sets, transported versus direct,
for each target and defects zero through two.

Run `bash replay-rank7-row9-first.sh ledger` to regenerate the input
census and coverage, `verify` for selected cold solver replays,
or `full` to rerun every unscreened profile without saved banks.
