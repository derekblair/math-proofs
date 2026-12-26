# A seven-point affine basis needs at least fourteen corrections

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), an affine-rank-six seven-site short side cannot have twelve corrections at either distance. The magnitude-54 short Walsh peak requires at least twelve, and the scalar relation forces the count to be even. Thus the new local floor is fourteen. This does not settle larger counts, the other short ranks, or the conjecture. The proof is a written reduction with exact finite replay, not Lean verification.

The [phase geometry reduction](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-TWELVE-CORRECTION-GEOMETRY.md) reduces the transverse radical to a negative three-point support on a low two-plane, with nine ordinary corrections in the complementary half. Both [interior modes](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-TWELVE-INTERIOR-EXCLUDED.md) are already excluded locally. The exact transverse check covers 455 eligible planes, nine coordinate-permutation representatives, and 256 valid local pin configurations. All have zero required collapsed pairs on the short side.

## The full signed symmetry gives four cases

Write a low six-bit word as seven bits modulo common complement, with the zeroth bit chosen to be zero. A permutation of all seven coordinates acts linearly on these low words by choosing the zeroth bit again. The low Hamming weight either stays fixed or becomes its complement in seven. The recentered short signs are constant under these changes: + at 0,1,6, − at 3,4, zero at 2,5. Thus this group preserves the centered row, the correction signs and the frequency-layer conditions. Apply all 5,040 such maps to the existing normalized pin configurations and choose one representative from each common orbit. There are four classes, containing 96, 96, 32 and 32 of the enumerated local rows.

## Opposite capacity and exact means

The short row is centered weight 86, with 21 zeros on the opposite phase half. Nine short ordinary corrections occupy that half, so upper=12. The [opposite capacity inequality](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-CUT-PHASE-BUDGET.md) gives p≤2 at total budget 20 and p≤4 at total budget 23. For all four representatives test the exact opposite means for those entire ranges. All twelve checks at budget 20 and all twenty checks at budget 23 terminate with zero survivors.

Decode [the replay](w136-m23-min7-r6-k12-complete-2143.tar.gz.b64), unpack it and run `bash replay.sh`. It regenerates the transverse local census, the symmetry classes and all opposite checks. The separate interior replay and signed moment reduction are linked above.

## A separate peak obstruction for rank five

The only rank-four or rank-five seven-cut type allowed at fourteen by the [phase-budget screen](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-CUT-PHASE-BUDGET.md) is rank five with centered weight 68 and B=2. In fact B=2 fails at every count for both exceptional rank-five weights, 68 and 92.

The [two-pin phase argument](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-AFFINE-BASIS-TWO-PINS-ALL-COUNTS.md) makes the radical transverse and puts the two corrections at opposite signs in one short period coset. Let U be their Walsh contribution. Because their characters agree everywhere on H, U vanishes identically on H. Normalize the support half to bit zero. For each y in H, the full correction values at y and its radical mate are T(y) and −T(y). The mate lies outside H, where the centered A vanishes, so its scalar palette requires |T(y)|≤6. The equation on H then gives |A(y)|≤36.

But the weight-68 charts have a +52 peak, and the weight-92 charts a +60 peak. These values follow by normalizing the six affine-basis signs and testing each location and sign of the extra point, as in the [small check](w136-m23-min7-r5-weight68-peak-2143.py). Thus both exceptional rank-five types need at least four support-half corrections, and every rank-four or rank-five seven-cut needs at least sixteen corrections.
