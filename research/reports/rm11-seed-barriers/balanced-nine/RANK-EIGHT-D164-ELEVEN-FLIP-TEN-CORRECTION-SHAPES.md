# Ten-correction size-eight sides at d=164: new exclusions and weights

This reduces the deficient size-eight side in the eleven-flip branch
of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
This is not a closure of the branch and is not Lean-verified.

## Nonzero correction XOR: the 58-weight row is impossible

Use the notation of the [size-eight reduction](RANK-EIGHT-D164-ELEVEN-FLIP-SMALL-SIDE-REDUCTION.md).
On the six-dimensional affine spectral half, write A=2B. The
positive signed-basis-plus-extra row with the extra point 63
has B=13 at 0, the six unit vectors, and 63, and B=−3
everywhere else on that half. This is the spatial weight 58
case. These eight peak frequencies are an affine spanning set
in the half and XOR to zero in affine coordinates.

On the active half the negative term count n in T=10−2n is odd.
At B=13 the signed magnitude test 2A−6T=±b forces T=8:
among T∈{8,4,0,−4,−8}, only 52−6(8)=4 is in the
signed palette. Thus at each of the eight peaks exactly one
of the ten signed characters is negative.

Each such character is negative on an even number of peaks:
its affine phase sums to zero on the eight-point affine
relation. There are eight negative incidences in total, so
at least six characters never go negative on the peak set.
Because the peaks affinely span the half, each of those
characters restricts to the constant +1 on the entire half.
But the ten projected spatial locations are distinct, and at
most two distinct locations can restrict to a constant on
that half: their linear parts must be in its one-dimensional
annihilator. This is a contradiction, also with pairing.

The remaining nonzero-XOR small spatial weights are 82 and
94. In a low-pair direction, the opposite weights are
57 or 45 for one correction, and 54 or 42 for no correction.

## Zero correction XOR: the spatial weights form a short list

If projected correction XOR is zero, n is even everywhere:
it has constant parity, and the palette at an A-zero point
requires |T|=2 or 6. Take q0=1+bit1(n). The actual phase q
agrees with q0 outside the spectral hull, and q−q0 has degree
at most two. The q=q0 branch was excluded by the
[ten-term exact sign screen](RANK-EIGHT-D166-TEN-FLIP-COMPLETE-EXCLUSION.md).
That screen permits either sign lift whenever W=0 and imposes
no restriction on a at the correction sites, so applies to
paired sites as well.

If the hull has codimension at least three, a degree-two
function supported there is zero. Thus the hull has rank five
or six. In rank five the phase difference is exactly the hull
indicator; in rank six it is the hull indicator times an
affine function. To make a necessary magnitude test in rank
six, allow either phase at each frequency independently.

Normalize a signed affine basis of the eight spectral sites
to positive. Enumerate the remaining sites outside the basis
and their signs; invert the ternary transform and then take
its integer transform B within the hull. The exact counts by
centered spatial weight (counting normal-form redundancy) are:
```text
hull rank 5:   52 (10), 76 (390), 100 (75)
hull rank 6:   76 (21), 88  (35), 112  (1)
```
The finite replay checks that 2^(8−r) B can fit the
signed palette plus 6(10−2n), with n restricted to be even.
These are magnitude survivors, not joined correction rows.

For p=0 the opposite side has one correction and spatial
weight in {27,39,51,63,87}. For p=1 it has no correction
and spatial weight in {24,36,48,60,84}. This uses the
[two-sided support weight identity](RANK-EIGHT-D164-THIRTEEN-FIFTEEN-FLIP-EXCLUSION.md)
and the [low-pair direction count](RANK-EIGHT-D164-ELEVEN-FLIP-LOW-PAIR-DIRECTIONS.md).

Replay: `python3 rank-eight-d164-ten-correction-shapes.py`.
