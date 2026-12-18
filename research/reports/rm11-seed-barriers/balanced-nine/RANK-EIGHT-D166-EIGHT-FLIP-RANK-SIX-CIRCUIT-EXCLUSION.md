# The eight-flip affine circuit is impossible at d=166

This excludes the final rank-six eight-flip shape in both
remaining rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
At eight flips, only affine ranks four and five remain.
This is a written proof with exact finite replays, not Lean.

## The projected shapes

There are 28 pair directions because the original eight-point
affine circuit has no four-point dependency. Each collapses
exactly one pair, so the [uniform small-side bound](RANK-EIGHT-D166-EIGHT-FLIP-RANK-SIX-FOUR-SIX-EXCLUSION.md)
applies there. All other directions are unpaired. Outside
the affine direction span the projection remains a rank-six
eight-circuit. Inside the span any non-pair direction is the
XOR of a four-subset, and its complementary four-subset has
the same XOR (six-subset XORs are already pair directions).
In the projection these two disjoint four-subsets are
affine planes, in a combined affine span of dimension five.
Their two direction spaces are independent and the anchor
difference is outside their sum, since the projection has
affine rank five.

For a size at most eight, full side rank is handled by
the earlier independent-lift argument; in deficient rank
the earlier small-side arguments handle all correction
counts except eight. Those arguments do not require the
full eight-point projection to be affinely independent.
We may thus use all eight corrections, with their signs
equal to the centered spatial half-row a at the eight
unpaired locations.

## Zero-XOR phase replay

Both projected sets have XOR zero, so the parity of the
number n(y) of negative terms in T(y)=8−2n(y) is constant.
It must be odd, since at every zero of A the equation
2A−6T=σb requires |T| equal to 2 or 6. Define q0(y) as
the second bit of n(y), a quadratic polynomial because
it equals the sum of products of all pairs of the affine
negative-sign indicators. The phase q of σ equals q0 at
every zero of A. Hence q−q0, also of degree at most two,
is supported inside the affine spectral hull of A.

Normalize the correction basis and its signs by affine
coordinate and sign changes. On a rank-six circuit normalize
all seven basis signs to positive and the last to negative.
In the two-plane case take both plane bases with positive
signs and allow exactly one of the two remaining signs to
be negative. These are all odd patterns modulo affine signs.

If q=q0, no hull needs to be considered. Otherwise the
hull has codimension at most two, since an indicator of
each defining affine coordinate divides the supported
Boolean polynomial q−q0. On a rank-five hull the nonzero
difference is its indicator; on a rank-six hull it is the
hull indicator times an affine function. Every such possibility
is enumerated. For each side phase of polar rank six, use
its Walsh transform W. At a correction site in the support
of W, both possible outer spatial lifts of a bent extension
must have sign W(x)/16. This is a necessary sign condition
with no common-lift assumption.

For the two-plane shape no phase passes; the same is true
for the circuit with q=q0 or a rank-five hull. In the
remaining circuit case all 256 passing phases have W=0
at **every** correction position. Since those positions
span the coordinate spatial 6-flat x7=0 in the normalization
and the support of W is an affine hyperplane, its support
must be x7=1. Consequently q(y+e7)−q(y)=1 everywhere, whereas
q0(y+e7)=q0(y). The support of q−q0 has exactly 64 positions,
so is the entire rank-six affine hull. In particular σ=−σ0
there, where σ0=(-1)^q0. The hull projects bijectively to
the six coordinates on which the normalized correction
characters depend.

## Joining the two eight-point peaks

On this hull write A=2B as before. The size-seven basis
would give a peak |A|=54, greater than 42. For size eight,
2A−6T=σb with σ=−σ0 requires |B| in {2,6} off the magnitude-six
peaks of T, and in {6,10,14,18} on those peaks. At |B|=14,
the sign of B must equal σ0. Among all signed affine-basis
normalizations with an eighth point, the replay finds only the
six-circuit with negative extra sign meeting the magnitude
union. It has exactly eight |B|=14 sites. In the normalized
correction geometry the |T|=6 set also consists of exactly
eight points, the circuit {0,e1,…,e6,sum ei}: one for each
normalized frequency of Hamming weight 0, 1, or 6.
Thus the two peak circuits coincide and their signs determine
the affine phase on their whole six-dimensional hull.

The final replay tries all 8! bijections of the two peak
circuits, which enumerate every affine map making them
coincide. For each, fix the affine sign from the eight peak
signs and take the integer inverse Walsh transform. In every
case it is zero at all eight correction positions. The
coordinates in the actual 7-space project these positions
to the same six coordinates, because the chosen correction
span is x7=0. This contradicts the required nonzero a signs.

Every direction now has both sides of size at least nine,
contradicting the previously replayed code moments (or the
[23-point Griesmer check](RANK-EIGHT-D170-ZERO-TWO-FLIP-EXCLUSION.md)).
Hence the eight-circuit flip set is impossible.

Replays:
```sh
c++ -std=c++20 -O3 rank-eight-d166-zero-xor-eight-correction-phase.cpp -o /tmp/eight-zero-phase
/tmp/eight-zero-phase
python3 rank-eight-d166-eight-circuit-peak-join.py
```
