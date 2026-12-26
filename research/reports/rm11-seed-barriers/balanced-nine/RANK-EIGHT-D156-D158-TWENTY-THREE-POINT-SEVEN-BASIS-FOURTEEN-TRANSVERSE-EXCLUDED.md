# Fourteen corrections cannot have a transverse radical on a seven-point basis

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), an affine-basis seven-cut with fourteen local corrections cannot have its quadratic radical transverse to the short frequency hull. Both distances are covered. A radical inside the hull is still open at fourteen, so this does not raise the [fourteen-correction floor](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-AT-LEAST-FOURTEEN.md) on its own. The proof uses exact finite replays, not Lean.

## Normalize at the short peak

As in the [twelve-correction geometry](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-TWELVE-CORRECTION-GEOMETRY.md), move the −54 peak to zero. Now the correction count is fourteen. The lattice of T at that peak is multiples of four, and the scalar palette permits only T=−12. Thus exactly one correction is positive and thirteen are negative, and the phase sign at the peak is positive. Their XOR is again the period vector e. The quadratic phase has the same polar matrix `sum xxᵀ+eeᵀ`: its exponent is the second bit of the negative-summand count (any affine offset would not affect polarity).

Normalize the transverse radical to e and its support half to bit zero. Write −C for the signed sum of the corrections on that half. The phase sign on its radical mate agrees with the peak, and the mate lies outside the short hull. Its signed T is therefore 12−2C∈{−2,6}, giving C=3 or 7. Depending on where the sole positive lies, the support-half count B is 3,5,7 or 9. The XOR of the projected coordinates on each half is zero: the polar matrix kills e, giving XOR e on bit one, and the total correction XOR is e.

## Work from the easier half

For B=3 the three support-half negatives have XOR zero, so form a linear plane minus zero. The ordinary half contains six-bit weights 3 or 4 at its negative sites and one positive ordinary site. For B=5, the support half contains four negatives and one positive. The positive low position is their XOR, and all five are distinct. In both cases use the full seven-coordinate symmetry of the recentered short signs and enumerate the ordinary half against its exact paired scalar constraints.

For B=7 or 9, instead start at the smaller ordinary half. At B=7 its six negative coordinates determine the ordinary positive point by their XOR. At B=9 it consists of five negative coordinates with XOR zero. There are respectively 203,350 and 5,096 eligible unsigned sets after using these XOR conditions and the ordinary signs. Quotient by the seven-coordinate symmetry and reject if a frequency pair has no allowable support-half value. This leaves fifteen signed charts at B=7 and one ordinary chart at B=9. In the latter case fixing the positive support point up to the stabilizer expands it to seventeen. The remaining support sites are found by the same exact interval checks and full phase and pin tests.

| B | Signed local pin rows | Representatives after symmetry and pair budget | Opposite means at w=20 | Opposite means at w=23 |
|---|---:|---:|---:|---:|
| 3 | 2,316 | 89 | 52 | 226 |
| 5 | 2,496 | 456 | 399 | 1,277 |
| 7 | 1,125 | 561 | 326 | 1,387 |
| 9 | 109 | 60 | 67 | 184 |

On the complementary phase half the capacity is 21−(14−B), and the opposite budget requires at least 8+4p at w=20 or 4p at w=23, as in the [general phase-budget reduction](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-CUT-PHASE-BUDGET.md). Use these bounds and the number of fixed short paired sites to enumerate every eligible p. All opposite counts in the table terminate with zero survivors.

Decode [the replay](w136-m23-min7-r6-k14-transverse-2147.tar.gz.b64), unpack it and run `bash replay.sh`.

## Two support-half corrections also fail for an interior radical

At an interior radical z with support bit h, the peak mate still satisfies `σ(z)T(z)=12−2C`. If both of the two support-half corrections are negative, C=2. The scalar palette at z then requires h=1 and A(z)=−6, but the bit-one XOR is zero for an interior radical; two distinct points cannot have this XOR. If one is positive and one negative, C=0. The palette instead requires h=0 and A(z)=18, so z has low Hamming weight one or two. The bit-zero XOR is e, forcing the two opposite signs to share a zero coset. Thus both are paired.

Choose normal masks 1 and 3 for the two weights and normalize the positive site to high bit zero. The zero coset has low weight two or five and lies on bit zero. Coordinate permutations fixing the radical leave five possible representatives: two for mask 1 and three for mask 3. The exact paired scalar and signed phase replay leaves 58,368 local pin rows.

There are twenty centered zero sites and twelve ordinary corrections on the opposite phase half, so upper=8. Since p≥2, budget 20 fails. At budget 23 only p=2 survives numerically, and the bound is attained exactly. Both collapsed pairs are already occupied on the short side, so the opposite mean has no optional correction or sign change. Directly compute that single opposite mean row for every pinned local row. All 58,368 fail its scalar palette.

Decode [the independent interior-two replay](w136-m23-min7-r6-k14-b2-interior-2148.tar.gz.b64), unpack it and run `bash replay.sh`. The remaining fourteen-correction case must have an interior radical with at least four support-half corrections.
