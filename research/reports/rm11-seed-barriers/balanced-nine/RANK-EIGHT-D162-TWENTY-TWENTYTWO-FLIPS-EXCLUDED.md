# Twenty and twenty-two flips are impossible at half-distance 162

This excludes the two largest flip counts at d=162 in both remaining
quadratic-rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The remaining counts at this distance are even and at most 18.
This is not Lean verification or a solution of the whole problem.

At d=162 there are z=94 deleted sites and m+w=37. If w=20 or
22 then m=17 or 15, respectively. The exact short-code moment
bounds from the [half-distance 166 argument](RANK-EIGHT-D166-FINAL-EXCLUSION.md)
give a side with at most five or at most four spectrum sites,
respectively. An odd correction count is impossible on such a
deficient side. The earlier small-side exclusions at k≤16
transplant unchanged, including the k=16 bound at size five
in the [half-distance 164 argument](RANK-EIGHT-D164-SEVENTEEN-NINETEEN-FLIP-EXCLUSION.md).
These exclusions are applied to k, not the original flip count.

## The small side for k=18, 20, or 22

The correction XOR is zero (otherwise a deficient hull would
have rank six). The phase q agrees with the quadratic q0
given by the signed palette at A=0. Since the hull has
codimension at least three, q=q0 everywhere. With a_j the
number of magnitude-j values of T, the values of σT for
j=2,6,10,14,18,22 are respectively −2,6,−10,14,−18,22,
omitting magnitudes beyond k. This follows by checking
the constant parity of the negative-term count and the
second-bit expression for q0.

Let B_count count small correction sites in the Walsh
support. Parseval and the signed Walsh moment give
```text
a6+3a10+6a14+10a18+15a22 = 4k−16,
B_count = 2k−24−2(a10+a14)−6(a18+a22).
```
The [same affine-span and radical argument](RANK-EIGHT-D166-FINAL-EXCLUSION.md)
gives B_count≥4. Indeed if the correction affine span has
rank below six it cannot contain the support of W. At rank
six it equals that support, forcing B_count=k, more than
the displayed upper bound 2k−24 in all three cases.
At rank seven the count is positive and even and cannot
be two: the XOR of the correction subset in the Walsh
support half is zero. Thus every viable correction set
spans affine rank seven, and
a10+a14+3(a18+a22)≤k−14.

By the palette |A|≤24 at |T|=2 or 6, ≤48 at |T|=10 or 14,
and ≤72 otherwise. Enumerate all signed affine-basis
normalizations up to the applicable size bound, requiring
3 #(|A|>48)+#(24<|A|≤48)≤k−14 and |A|≤72.
The surviving triples are (spectral rank, spectral size,
centered spatial weight):
```text
k=18: (2,4,32), (3,4,80), (4,5,88)
k=20: (1,2,64), (2,4,32), (3,4,80), (4,5,88)
k=22: (1,2,64), (2,4,32), (3,4,80)
```
The rank-one basis has centered support an affine six-flat.
The rank-two case is the positive flat and its centered
support is an affine five-flat. Unpaired corrections must
lie in the centered support. Thus the rank-one case
requires at least one occupied paired correction, and
the rank-two case at least two, to achieve affine rank seven.

## Pairing with the other side

Let p be the number of collapsed pairs. Opposite corrections
number k'=w−p−k and the opposite centered spatial weight is
w'=128+w−3p minus the smaller-side weight. The opposite
size is determined by the actual smaller-side size, not only
by its upper bound.

For w=22:

- At k=22 necessarily p=0. The size-four shapes leave an
  eleven-site side with k'=0, which is scalar-impossible.
  The size-two shape would require a paired correction,
  also impossible. Its opposite target (size,k',w')=(13,0,86)
  is scalar-impossible independently.
- At k=20, size four leaves size eleven. If p≥1 then k'≤1
  is impossible. If p=0, the unpaired k'=2 sign pins fail.
  Size two leaves size thirteen; p=0 is ruled out by the
  support flat. At p=1 the pair must be occupied on the
  small side, so the opposite singleton of weight 83
  is unpaired, and has zero sign-pin passes. At p=2 the
  opposite zero-correction weight 80 fails the phase screen.
- At k=18, p≥3 would give k'≤1 at size eleven, impossible.
  The rank-two flat requires p≥2 and at p=2 the opposite
  weight 112 is absent at k'=2. The rank-three shape
  yields (k',w')=(4,70),(3,67),(2,64) for p=0,1,2.
  Only (4,70) passes the scalar table, and its unpaired
  sign pins all fail.

For w=20:

- At k=20 necessarily p=0 and k'=0. The small support-flat
  cases are impossible because they would contain all
  corrections in affine rank at most six. Size four,
  weight 80, leaves opposite size thirteen, weight 68,
  absent at k'=0. Size five leaves size twelve, which
  has no zero-correction scalar row.
- At k=18 the size-four rank-two flat requires p≥2;
  p=2 gives size thirteen, k'=0, weight 110, absent.
  The size-four rank-three shape gives at opposite size
  thirteen the targets (k',w')=(2,68),(1,65),(0,62).
  The singleton and zero-correction targets are scalar
  impossible. The two-correction case is unpaired and
  has zero sign-pin passes. The size-five shape gives
  at opposite size twelve the targets (2,60),(1,57),(0,54).
  The singleton and zero-correction targets are scalar
  impossible, and the two-correction target has zero
  unpaired sign-pin passes.

The eleven-site census and all sign-pin data come from the
[five-flip eleven-site replay](RANK-EIGHT-D164-FIVE-FLIPS-EXCLUDED.md).
The twelve- and thirteen-site censuses and sign screens use the
[final half-distance 164 generators](RANK-EIGHT-D164-FINAL-EXCLUSION.md),
with correction upper bound three instead of one at size
thirteen. The census is independent of the later opposite
correlation budget used by the checker: this proof uses only
the scalar normal forms and sign pins, or rank failure
when the correction count is zero. When a positive correction
count is checked via sign pins rather than scalar impossibility,
the opposite corrections are all unpaired as shown above.

```sh
python3 rank-eight-d162-high-flip-small-shapes.py
# Use the linked recipes to build /tmp/five-s11.out and d164 binaries.
# The third checker argument only affects the later budget, not the pins.
/tmp/d164-shapes 4 3 | /tmp/d164-cuts 4 3 19 > /tmp/d162-size12.out
/tmp/d164-shapes 5 3 | /tmp/d164-cuts 5 3 18 > /tmp/d162-size13.out
python3 rank-eight-d162-high-flip-opposite.py /tmp/five-s11.out /tmp/d162-size12.out /tmp/d162-size13.out
```
