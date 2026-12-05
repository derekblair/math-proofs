# The seven-dimensional branch cannot have restricted polar rank two

In the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
a seven-dimensional minimum span cannot have restricted polar rank two.
This closes a branch of the reduction, not the original problem.
The proof combines written reductions and exact integer replay;
the end-to-end exclusion is not Lean-verified.

## Closing the last singleton count

The normalized exterior row has at most sixteen nonzero Walsh cells (integer energy 16),
four plane cells and the origin, so at most 21 singleton locations
are possible. The singleton count is odd. Earlier arguments give:

- [Five or fewer](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-SMALL.md),
  [seven](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-SEVEN.md),
  and [nine](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-NINE.md).
- [Eleven and thirteen](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-THIRTEEN.md),
  [fifteen](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-FIFTEEN.md),
  and [seventeen](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-RESTRICTED-RANK-TWO-HYPERBOLIC-SEVENTEEN.md).
- [Nineteen](RANK-EIGHT-D158-RANK-SEVEN-RESTRICTED-RANK-TWO-NINETEEN-SIGNED.md).

At 21 the three exterior supports are disjoint, the origin is a
singleton in the nonzero sheet, and the singleton locations span
all seven dimensions by the
[maximal-support lemma](RANK-EIGHT-D158-RANK-SEVEN-RESTRICTED-RANK-TWO-MAXIMAL-SUPPORT.md).
Only restricted quadratic weights 32 and 64 need be considered.

## Balanced restricted digit

There are 6,575 geometric charts and 5,102 cubic keys after
applying the four-block quadratic-compatibility conditions from
the nineteen-singleton case. Joining the exact third-digit words
gives 175,144 pairs, of which 39,238 pass the augmented Gram bound
and 12,277 pass the available Walsh intervals and global moments.
None passes the final inverse-transform margins.

## Weight-32 restricted digit

There are 1,039 normalized charts and 991 cubic keys.
The three-block enumeration and join gives 158,180,984 pairs.
Of these, 7,807,956 pass the augmented Gram requirement,
5,456,165 pass the available Walsh intervals and moments,
and 13,374 pass the marginal and global quota checks.
Checked linear maps preserving the quadratic reduce these to 386
representatives. Exact nonnegative integer multipliers exclude
375 linear relaxations, with least strict gap 983.

For the remaining 11 representatives, use the inverse-transform
constraints to restrict each site's occupancy. The XOR of the sites
is determined by the cut parity at the seven basis frequencies.
Enumerate all but the last optional doubleton in sorted order;
the last is then forced by XOR. Direct evaluation of the complete
Walsh menu yields exactly 20 unsigned completions in this bank.

There are six singleton shapes among these completions. On each
shape, seven independent linear shears normalize seven singleton
sheet choices. The origin sheet is fixed, and parity is fixed
because there are six doubletons. Exactly 4,096 normalized sheet
assignments need testing per shape. Eight per shape satisfy both
the exterior Walsh palette and the required affine difference of
the exterior and restricted quadratic digits. This gives 160
lifted supports. For each, quotient signs by affine characters and
test all $2^{24}$ remaining assignments modulo three. Across the
2,684,354,560 tests the smallest number of zeros is 40, whereas
a completion requires ten. No signed support in this branch survives.

## Reproduction

Join [part 0](w136-rank7-r2-twenty-one-signed-1108-part-00.b64)
and [part 1](w136-rank7-r2-twenty-one-signed-1108-part-01.b64),
decode and extract (gzip SHA-256
`f638197c4e848959a016dae0435657a049954c121ec2eb756d4cb01660fc5f81`).
Run the replay with the
[public cubic representative data](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat).
The [terminal](w136-rank7-r2-twenty-one-signed-1108-terminal.log)
includes the dual check, unsigned census and end-to-end signing count.
The integer verifier does not call a numerical optimizer. The
[fresh source replay](w136-rank7-r2-final-fresh-replay-1116.log)
matched the full bank and every sign histogram.

As an independent cross-check, Gemini Neon (XHigh) supplied an
[unsigned example](w136-rank7-r2-independent-peer-witness-1116.json)
for the weaker palette-only problem. Direct integer evaluation
verified it, and a checked linear map sends both of its supports
to bank row 203. It is not a signed solution.

Together with the earlier [polar-rank-zero exclusion](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-NONZERO-RESTRICTED-DIGIT.md),
only restricted polar ranks four and six remain in this seven-dimensional
branch. An eight-dimensional minimum span and other parameter branches
are still open.
