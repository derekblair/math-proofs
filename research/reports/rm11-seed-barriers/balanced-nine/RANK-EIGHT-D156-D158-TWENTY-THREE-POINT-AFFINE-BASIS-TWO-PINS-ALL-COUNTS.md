# Two phase-support corrections are impossible for an affine-basis six-cut

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), an affine-basis six-cut cannot have exactly two corrections on its quadratic Walsh-support half at either distance. The [short count floor](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-AFFINE-BASIS-AT-LEAST-SIXTEEN.md) gives k≥16; the argument below rules out B=2 uniformly for all those counts without any additional large enumeration. It does not exclude larger B or prove the original conjecture. It is not Lean-verified.

## The two signs must be opposite

The [short phase screen](RANK-EIGHT-D156-D158-NINETEEN-POINT-SIX-CUT-PHASE.md) forces the exceptional phase q=q₀+1_H for this affine-basis short side at the applicable counts. If B=2, the XOR of the two distinct corrections is the polar matrix of 1_H applied to the radical, so the radical is transverse to H. In the [normalization for two support-half corrections](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-RANK-FIVE-FOURTEEN-TWO-PINS.md), the radical is the sixth frequency axis, the support half has sixth spatial bit zero, and the two distinguished spatial sites differ by the seventh axis but lie in a single short period coset.

Let U and V be the correction transforms from the support half and its complement. At a frequency y and its radical translate z+y, the two full correction transforms are U(y)+V(y) and U(y)−V(y). Their phase signs agree because the Walsh support has sixth bit zero. Pick y with seventh bit one, so both y and z+y are outside H. The centered row vanishes at both frequencies. The signed scalar palette then gives σT∈{−2,6} at both. Their average is σU∈{−2,2,6}, so U(y) is nonzero.

If the two corrections had the same sign, their characters at y would be opposite (their sites differ by the seventh axis), and U(y) would vanish. Thus the two signs are opposite. A nonzero centered coset prescribes the same sign to every ordinary correction in it. The two points must instead both be paired corrections in a zero coset, requiring at least two collapsed pairs.

## The budget contradiction

The centered short row has weight 84 and repeats along the two period coordinates. The complementary half has 22 zero sites. All k−2 corrections on that half are ordinary, giving the opposite mean capacity `upper = 24−k`. The [opposite mean inequality](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-RANK-FIVE-FOURTEEN-TWO-PINS.md), applied to the same centered weight and total budgets, requires

    24−k ≥ 2k−22+4p   at w=20,
    24−k ≥ 2k−30+4p   at w=23.

With p≥2 these imply k≤12 and k≤15 respectively, contradicting the floor k≥16. Hence a surviving affine-basis six-cut at either distance has at least four support-half corrections.
