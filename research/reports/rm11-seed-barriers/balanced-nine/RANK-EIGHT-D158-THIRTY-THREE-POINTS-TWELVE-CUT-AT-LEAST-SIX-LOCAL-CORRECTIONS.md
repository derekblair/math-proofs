# Five local corrections are excluded at a 33-point twelve-cut

In the weight-136, rank-eight, half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), consider a 33-point spectrum with a minimum cut of size twelve. The short row must use **at least six local corrections**. This excludes the entire five-correction branch, not the twelve-cut or the original open problem.

The [previous audit](RANK-EIGHT-D158-THIRTY-THREE-POINTS-TWELVE-CUT-FIVE-CORRECTIONS.md) counted 155 short-row scopes and left 70 opposite means, all at chart 478. The short bank had imposed the sign at a correction whenever the phase coefficient was nonzero, but relaxed the nonzero requirement at a corrected centered zero.

## The missing phase pin

At a short correction with centered coordinate zero, the phase Walsh coefficient cannot vanish. In the two-entry fold, absorb any subtraction into the second phase sign. Write each centered entry as εe for ε in {−1,1} and e in {−1,0,1}. The correction component is ε when e=1 and zero otherwise. A zero folded phase means that the phase signs are opposite. A zero centered fold then forces the two e digits equal: the sum of centered entries lies between −2 and 2, so zero modulo three is integer zero. The two correction terms consequently cancel, contrary to a nonzero folded correction. The same argument applies on the opposite side. The Walsh supports of the two phase restrictions are complementary. In common tangent coordinates the second phase is the first multiplied by a character and a constant sign, so their supports are translates. The translating character is nontrivial on the one-dimensional tangent radical, since otherwise that direction would also be in the ambient radical. The two affine support halves are therefore disjoint.

A direct integer character-sum replay rechecks the center, palette and phase of the published 70 means. Both p=2 rows have one short centered-zero correction off phase support; all 32 p=4 rows have two. These 34 rows cannot lift regardless of the opposite data.

## The 36 one-pair rows

There are no short collapsed corrections in the p=1 rows. For each valid mean leaf, the opposite phase support determines one spatial half. If the one collapsed pair is already placed on that half, the other half has fixed magnitude-one sites, exactly as in the [earlier lift](RANK-EIGHT-D158-THIRTY-THREE-POINT-TWELVE-CUT-FOUR-ONE-PAIR-PINS.md). Otherwise that other half must contain the sole remaining collapsed pair. It cannot be an occupied opposite correction there by the phase-pin argument. Enumerate each available centered-zero location of the resulting blank in that half and remove it from the required magnitude-one sites. For this exclusion it is safe to leave that location in the optional set: this only enlarges the candidates.

For each resulting fixed set, use the paired palette and its exact square-norm equation to enumerate possible difference magnitudes. Factor the optional-site Walsh matrix modulo 17, join the signed ordinary correction locations, and recheck the integer Walsh equations. Increase the magnitude enumeration guard from 128 to 1,000,000; the free-column guard remains 12. Either guard returns a survivor rather than a rejection. All 36 rows terminate with zero survivors, so no abstention was used to infer any exclusion.

## Replay

Decode [the source bundle](w136-m33-k5-full-lift.tar.gz.b64), verify compressed SHA-256 `b17f772eac1954d6c80a0b6cb9f0c7a1c31677bdf33c8eaf7f090a37ea4b370a`, extract, and run `bash replay.sh` with Python 3 and C++20. The [terminal record](w136-m33-k5-full-lift-terminal.log) gives the independent character-sum results and the 36 complete opposite tests. The original 155-scope enumeration remains in the previous audit; the new bundle does not redo it.

The [folded cancellation lemma](CutTwelveCollapsedPin.lean) passed Lean 4.34.1. Lean 4.34.1 also recomputed the chart spectrum and checked a specific impossible pin on [each of the 34 concrete rows](CutTwelvePins.lean), using kernel `decide`. The 36 opposite lifts and the earlier bank coverage still rely on external exact checks, so this is not an end-to-end Lean proof.
