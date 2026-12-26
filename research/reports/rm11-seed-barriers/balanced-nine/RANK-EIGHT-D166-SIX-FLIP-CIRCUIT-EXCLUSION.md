# Six flips are impossible at half-distance 166

This closes the six-flip branch at d=166 for both remaining
rank-eight profiles in the
[balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4).
It is a written proof with an exact finite replay, not a Lean proof.
Other flip counts at d=166 remain open.

The previous low-rank and affine-basis exclusions leave only
the six-point affine circuit. Its span has dimension four
and its 15 pair differences run through all nonzero
directions in that span without repetition (a repeat would
give a proper four-point dependence). Each internal
direction therefore collapses exactly one pair. The argument
in [the affine-basis exclusion](RANK-EIGHT-D166-SIX-FLIP-RANK-FIVE-EXCLUSION.md)
for a single paired slot applies unchanged: corrections of
size four or less give full half-row rank by the low-rank
correction lemma, five terms give full rank by odd parity,
and neither eight nor nine spectral points is possible.

For a transverse direction the correction split is unpaired.
The previous full-rank eight-point peak and nine-point join
exclude these sizes when the centered half-row spectrum spans
dimension seven. In a deficient side all six corrections
must be present: at most four force full rank by the same
low-rank lemma, and five do so by parity. Write its equation
as 2A−6T=σb with b in {12,−4,−20,−36}. The projected
circuit still has XOR zero. Odd sign product gives T absolute value 0 or 4 everywhere,
contradicting T of magnitude 2 or 6 where A=0. Thus the sign
product is even. With an affine change of coordinates,
translation, and affine signs, the circuit is normalized
to {0,e1,e2,e3,e4,e1+e2+e3+e4} with all signs positive:
even sign assignments are precisely the restrictions of
affine signs to the circuit.

Define σ0 by σ0 T=6 at |T|=6 and σ0 T=−2 at |T|=2.
In normalized coordinates its phase is
y1+y2+y3+y4+sum_{i<j} yi*yj over F2; in particular it has
polar rank four. Also |T|=6 on one affine codimension-four
flat and equals 2 outside it. The degree-at-most-two
difference between the side phase of σ (polar rank six)
and the phase of σ0 is nonzero, but vanishes off the affine
spectral hull of A. In affine coordinates a polynomial
supported in a codimension-c flat is divisible in the
Boolean polynomial ring by the product of its c defining
coordinate indicators. Hence the hull has rank at least
five. At rank five, the phase difference is exactly the
indicator of the hull, and σ=−σ0 throughout it.

On a rank-five hull write A=4B, with B the integer Walsh
transform of the centered half-row in five dimensions.
At a regular point |B| is 1 or 3; at a peak of |T| it is
3, 5, 7 or 9. The phase of σ factors through the four
circuit characters and the two defining hull coordinates.
To have rank six, these six characters must be independent:
otherwise the polar form factors through at most five
coordinates and has even rank at most four. Thus the
circuit direction space projects injectively to the hull,
and the peak intersection is an affine line.

On a rank-six hull write A=2B. Where σ agrees with σ0,
both peak and regular require |B| in {0,4,8,12}. Where
they differ, peak requires |B| in {6,10,14,18} and regular
requires |B| in {2,6}. Hence B is even, and the difference
on the hull is B/2 mod 2, an affine function (reduce the
Walsh sum modulo four). If the projected circuit direction
space has dimension three, the phase σ0 has restricted
polar rank at most two and the same holds for σ. This
contradicts the fact that the rank-six side quadratic
has rank at least four on any hyperplane. Thus the
projection has rank four. Let L be the four-dimensional
space of its projected characters. If the linear part of
B/2 mod 2 belongs to L, the ambient phase of σ is the
phase of σ0 plus the hull indicator times an affine
function whose linear part on the hull is in L. Its polar
form then factors through the four original circuit
characters plus the hull coordinate, giving rank at most
four. Consequently the affine difference must vary on
the common kernel of L.

A rank-six spectral basis (size seven) has a centered
integer Walsh peak of 27, which doubles beyond the
36 cap. For the other sizes at most nine the replay
normalizes any affine signed basis, enumerates every
extra distinct spectral point and sign, and calculates
the integer Walsh transform of the centered ternary row.
It then tests the exact magnitude constraints. At rank
six it enumerates all 651 linear four-spaces and their
peak cosets, excludes projected ranks that cannot have a
rank-six ambient phase, and checks each remaining
pointwise signed equation over the 28 translated circuit
representatives and all affine phases. No signs survive.

Thus all 255 pairing directions have both sides of
size at least ten. The distinct-support binary affine
evaluation code has length 25, dimension 9 and minimum
distance at least 10. The existing exact moment check
rules it out (even with one smaller-side exception).
