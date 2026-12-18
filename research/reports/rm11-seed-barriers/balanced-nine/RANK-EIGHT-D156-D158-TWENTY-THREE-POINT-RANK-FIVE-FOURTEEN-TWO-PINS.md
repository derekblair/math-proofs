# A fourteen-correction affine-basis six-cut cannot have two phase-support corrections

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), an affine-basis six-cut with fourteen local corrections cannot have exactly two corrections on the Walsh-support half of its quadratic phase. This holds at both distances. It does not exclude fourteen corrections with a larger support-half count. The proof uses exact finite replays, not Lean.

## Three signed short configurations

The [twelve-correction exclusion](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-RANK-FIVE-TWELVE-CORRECTIONS.md) already derives the local normalization for two phase-support corrections. It applies at fourteen as well: the two sites have the same five-bit coordinate and differ by the seventh axis, and the phase-support half has sixth bit zero. Enumerate the same 54 pair charts, now with twelve ordinary corrections in the other half. The exact projected and lifted scalar tests find 14,280 projected candidates, 12,024,480 zero-XOR lifts, 232,800 full scalar passes, 110,400 rank-six phases, and 28,800 candidates satisfying both signed Walsh pins. In all of those the two distinguished corrections lie in a zero coset, so both consume collapsed pairs.

The first-five coordinates may be written as six bits modulo complement, by adjoining a zero bit before the five free bits. Permuting the six spectral basis sites permutes these bits, with a common complement if the new first bit was one, and with the same modulation of the centered row and the correction signs. Also shear the seventh bit by any affine function of the first six coordinates. These transform both sides of a potential completion, preserve the normalized short signed row, and do not change the number of common centered zeros. Reorder an opposite-sign distinguished pair when necessary by a seventh-axis translation. Exact generator closure on all 28,800 signed rows gives three orbits, of sizes 11,520, 11,520 and 5,760.

## The opposite means

Use the opposite radical-pair mean budget as in the [nineteen-point check](RANK-EIGHT-D156-D158-NINETEEN-POINT-TWO-CUT-TWENTY-TWO-EXCLUDED.md). The mean palette is {−18,−14,−10,−6,−2,2,6}, the averages of pairs of signed palette entries. In the opposite support half there are 22 short zeros and twelve fixed short ordinary corrections, so the capacity parameter is 10. If p is the total number of collapsed pairs and r counts unoccupied extra collapsed pairs on this half, the number l of ordinary adjustments obeys

    2l = 10 − 2·14 + 2(23+20+4w−6−84)/3 − 4p − r.

At w=20 this gives p≤1, impossible because the short side already has two occupied pairs. At w=23 it gives p≤3. For p=2 there are no extra pairs and exactly two ordinary adjustments. They can flip the default sign on a short zero or add a magnitude-two term at an available nonzero site; 22+30 such sites remain. For p=3 there are no ordinary adjustments or unoccupied extra pairs on this half. The additional collapsed pair can be outside this half, or occupied on one of its 22 short zeros.

For each representative, compute all 64 means by direct integer character sums. All 1,326 two-adjustment choices at p=2 and all 23 choices at p=3 fail the mean palette, before any further moment, occupancy or sign test. The separate general mean checker makes the same six rejections. No interrupted computation contributes to the result.

Decode [the replay](w136-m23-min6-r5-k14-b2-2116.tar.gz.b64), unpack it and run `bash replay.sh`.
