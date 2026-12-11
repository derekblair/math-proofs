# Nine corrections are excluded in rank-seven class 0

This is a case exclusion within the 25-point, affine-rank-eight,
weight-136, distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
It adds to the [five- and seven-correction
exclusions](RANK-EIGHT-D158-M25-RANK-FIVE-SEVEN-FOURTEEN-AND-RANK-SEVEN-SMALL.md).
The full rank-seven class, the 25-point branch and the original
problem remain open. This is exact external computation, not
an end-to-end Lean proof.

The paired moments and capacity filter leave 9,809 raw
radical slots, or 455 after symmetry. The fixed-active-bank
quotient runs on 453 slots. The two quota-seven slots
have an empty inactive bank, checked directly by the exact
conditional join. No choice on the active half can complete
an empty inactive bank, so both slots end without enumerating
that side. Across the remaining slots there are 803,446
paired palette joins, 653,767 signed-mass survivors, and
325,834 local pins.

The 5,040-element centered group yields 2,735 pin
representatives. Plain and optimized opposite runs reject
all 5,752 calls. An independent script recomputes all quota
calls and 256 direct signed Walsh controls.

## A smaller exact orbit census

The eight peak characters have one dependency involving
seven of them. The remaining character is fixed. Evaluating
the seven exchangeable characters and the fixed one gives
a bijective encoding of the spatial cube, with one parity
relation. Direct substitution of the adjacent transpositions
checks they all preserve the chart. The orbit question for
a signed pin is therefore the permutation of seven columns
of a binary matrix, with rows labelled by sign and fixed
character. Refining row and column colors by the multisets
of their neighbors' colors preserves equality across orbits.
Enumerating column permutations only within the resulting
color blocks and sorting the labelled rows gives exact keys.
Each key is an attained permutation of the input, so key
equality also certifies equivalence directly.

On this bank the refining solver emits the same representative
bytes as the full-group image census. It stores 2,735
canonical keys instead of 11,593,995 attained-image keys, and
evaluates 2,726,527 candidate column permutations across
325,834 input rows. These are counts for this replay, not a
general asymptotic speed claim.

Concatenate [part 0](m25-r7-nine-part-00) and
[part 1](m25-r7-nine-part-01), then base64-decode. The
gzip SHA-256 is
`fafc8e2d9aea0789be4127372484d8bfdec009018700afecea9ff4255e868f59`.
After extraction, run `bash replay-r7-k9.sh`.
