# Six affinely independent flips are impossible at d=166

For both remaining rank-eight cases of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
this excludes the rank-five six-flip shape. The only
six-flip shape left at d=166 is a rank-four six-point
affine circuit. Neither whole rank-eight case is solved
or Lean-verified.

Use the notation and exact full-rank half-row checks of
[the low-rank six-flip exclusions](RANK-EIGHT-D166-SIX-FLIP-LOW-RANK-EXCLUSIONS.md).
We prove that all pairing directions but one have both
spectral sides of size at least ten.

## Pairing directions in the flip span

The fifteen pair XORs, fifteen four-point XORs and the
six-point XOR of the affine basis are the thirty-one
nonzero directions of its span. Distinctness follows from
affine independence. In a pair direction exactly one flip
pair collapses. Each correction has at most five positions;
the affine rank of the correction is at most three if it
has four terms or fewer, and at five terms the odd parity
makes its half-row A nowhere zero. Hence both sides span
affine dimension seven. The nine-point cap rules out nine.
For an eight-point side the known peak basis forces T=3
throughout it. Three terms cannot do this, leaving five.
At the frequency 127 and each of its seven single-bit
neighbors exactly one of the five signed terms is negative.
As before the four initially positive terms have disjoint
spatial coordinate supports. At most one is the paired flip
slot (which has centered value a=0). The other positive
slots have spatial weight at least two. Four positive slots
are then possible only if the paired slot has weight one
and the three others weight two, using all seven bits.
The unique negative term must have their union as support,
of weight seven. It is unpaired and must have the nonzero
centered sign a there, but the normalized centered inverse
vanishes at weight seven. This excludes the eight side.

In a four-point-XOR direction all flips are unpaired and
their projected set has rank four and a unique dependence
of size four. The transverse argument for that projected
shape applies with no change: all corrections are unpaired,
including the cancellation of the two exterior points in
the rank-deficient case. Full-rank eight and nine sides
are already excluded. Leave the single six-point-XOR
direction unrestricted.

## Transverse directions and exact deficient-side join

Outside the affine direction span all flips are unpaired
and still form an affine basis after projection. Full-rank
sizes eight and nine were ruled out for such sides. A
deficient side must use all six correction terms (smaller
sizes force full rank). Their XOR t is nonzero, so the
zero set of the integer half-row A lies in the one parity
half where the signed transform T has magnitude 2 or 6.
A proper hull must be exactly the complementary half
of dimension six. Size seven there is impossible: its
affine-basis peak 27 doubles to 54, beyond the cap 36.

Project the six correction locations along t. This makes
a six-point affine circuit of rank four. On the two parallel
6-dimensional frequency halves, the signed transforms of
this circuit have opposite sign-product parities, because
the lift positions have XOR t. On the zero half of A the
parity must be even, and T determines σ from
2A−6T=σb. With all circuit signs positive, the transform
takes 6 at zero and ±2 elsewhere; the reconstructed σ
has quadratic phase. For a different even sign assignment
the phase changes only by an affine sign, since the even
assignments are exactly affine phases on the circuit.
The polar form on the other frequency half must be the
same. On that half the correction sign-product parity is
odd, represented by one minus sign with arbitrary affine
phase. The centered integer transform of A there is twice
the transform in six variables.

The exact replay enumerates the size-eight and size-nine
side spectra by signed affine bases in dimension six.
It enumerates the projected correction via the 651 linear
4-spaces, the 28 six-circuit shapes modulo translation in
four bits, and all affine phases (including translation
of the frequency argument). The pointwise equation and
polar relation are checked, followed by equality of the
unpaired correction signs and centered half-row signs.
There are 216 and 1,440 joins after that test, respectively.
For each, enumerate the 32 odd-parity spatial lifts and
reconstruct the full side quadratic sign. Finally enumerate
all ambient nonsingular bent extensions and require that
their dual signs at the six correction sites agree. None
does. The counts of assembled side quadratics are 6,912
and 46,080. This excludes deficient sizes eight and nine.

Thus for the 25-point affine evaluation code, all smaller
sides are at least ten except possibly one. The exact
dual-moment replay rules out such a code even allowing
that exception to have any size from one to nine.

```sh
python3 rank-eight-d166-six-flip-one-exception.py
c++ -std=c++20 -O3 -Wall -Wextra rank-eight-d166-six-flip-rank-five-join.cpp -o /tmp/d166-rank5
/tmp/d166-rank5
```
