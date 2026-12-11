# Rank-seven row 18 is excluded

The rank-seven, 31-point, minimum-ten branch of Lou, Xu and Wang's
[balanced nine-variable nonlinearity problem](https://arxiv.org/html/2610.17897v2#S4)
has a 27-row short-orbit catalogue. Row 18 (unsigned short weight 62)
has no extension in this branch. This brings the excluded count to
**25 of 27**; rows 9 and 11 remain open in this catalogue. Other
branches of the original problem are not excluded by this result.

## Exact coverage

The 16 quotient-fibre sizes 6 through 21 give 11,918 indexed profiles.
After admissible affine support bounds and exact projected tests, the
ledgers record 42,059,466 nominal phase trials, 319,215 compatible
projected signings, and zero physical survivors. Nominal counts are
solver trial counts, not counts of distinct signings or physical sets.

The final fibre size, 17, contributes 740 indexed profiles, 9,086,925
nominal phase trials, and 81,255 compatible projected signings. Its
last five indices were 36, 65, 278, 332 and 351. Profile 332 was also
replayed under another channel order: orders 0132 and 2130 produced
176 and 43 compatible projected signings respectively, and neither
gave a physical survivor. Symmetry representatives and intermediate
trial counts may change with the anchor.

## Exact character quotient and bounded storage

On a frequency support S, fix a base point a and a basis of the
differences x+a, x in S, choosing each basis vector from those
differences. Every sign pattern can be normalized by an overall sign
and multiplication by a binary character to be positive on a and all
chosen affine basis points. Indeed, specifying the character on the
independent differences is a consistent linear system. Remaining
character freedom vanishes on the span of these differences and has
no further effect on a normalized pattern. Enumerate the signs on
the dependent coordinates, invert exactly over F3, and recover the
other patterns by XOR translations and overall sign normalization.
The identity is a change of index in the inverse Walsh sum: the
product of two binary characters is the character of their XOR.
It applies separately to every admissible frequency support, so the
defect bound and spatial weight filter are unchanged.

Unsigned candidates may be flushed in batches. Each batch receives
the same complete sign search, including the final physical check;
the accumulated exclusion is a union over batches, not an assumption
that signs are independent. Independent differential tests compared
160 signed banks and 2,178 support banks to the unreduced enumeration.
A one-candidate batch also preserved the known synthetic positive
control and its physical support.

## Replay

Run `bash replay-rank7-row18-all.sh ledger` for regenerated coverage,
`verify` for coverage plus selected fresh replays, or `full` to rerun
every unscreened profile. For the final fibre alone run
`bash replay-rank7-row18-q17.sh verify`. The files here are exact
external computation, not an end-to-end Lean proof.
