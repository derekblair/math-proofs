# Eight affinely independent flips are impossible at d=166

This excludes the affine rank-seven eight-flip shape in both
remaining rank-eight profiles of the
[balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4).
Other eight-flip shapes, other flip counts, and lower distances
remain open. This is a written proof with exact replays, not Lean.

At this distance there are 23 nonzero ternary spectral sites.
We show that every pairing direction has at least nine sites
on both frequency sides, except possibly one direction. The
[previous pair-direction result](RANK-EIGHT-D166-EIGHT-FLIP-PAIR-DIRECTIONS.md)
handles all 28 directions collapsing a pair. Every other direction
is unpaired. If transverse to the flip span its projection is
still an affine basis; otherwise it is the XOR of a unique
even subset of the eight positions, of size four, six or eight.
The projection then has a unique affine dependence of that size.
We leave the single eight-XOR direction unrestricted.

## At most seven corrections

Use the half-row equation 2A−6T=σb for
b in {12,−4,−20,−36}. For unpaired terms the inverse correction
sign equals the centered spatial half-row a where it is nonzero.
In the even-side convention, when either partner is a flip,
g=h0+h1 is odd, a=−g, and a nonzero inverse correction
(ε_flip−g)/2 equals a. Moving the frequency side to the even
side changes signs consistently.

When the spectrum spans dimension seven, any size at most
eight is exactly an affine basis of size eight. This is ruled
out by the [independent-lift size-eight replay](RANK-EIGHT-D166-EIGHT-FLIP-FLAT-EXCLUSION.md)
for every unpaired correction count at most eight, without a
common spatial slice assumption.

In a proper hull, four or fewer corrections force full rank
by the low-rank correction lemma, and odd counts force A to
be nowhere zero by parity, also a contradiction. For six
correction sites without paired flips there are three cases.
If they are affinely independent, a spatial complement can be
chosen through their six original lifts, even if some other
flips are in the other slice; the [six-independent-point join](RANK-EIGHT-D166-SIX-FLIP-RANK-FIVE-EXCLUSION.md)
excludes the deficient size-eight case and the rank-six basis
peak excludes size seven. If they contain the four-point
dependency, the [two exterior points cancel on the zero half](RANK-EIGHT-D166-SIX-FLIP-LOW-RANK-EXCLUSIONS.md)
and force a polar rank contradiction; this uses the centered
sign equality, not the location of the original lifts.
If they form a six-circuit, the [even-circuit phase argument](RANK-EIGHT-D166-SIX-FLIP-CIRCUIT-EXCLUSION.md)
rules out small deficient sides using the equation alone.
These are all six-point subsets because the full projection
has at most one dependence.

## Eight corrections and a deficient side

The XOR t of the eight projected positions is nonzero in
the three cases under consideration (independent, dependency
four, dependency six). Write T=8−2n(y), where n counts the
negative signed-character terms. Its parity is a nonconstant
affine form with linear part t. At A=0 the equation gives
|T|=2 or 6, so n is odd. If the spectrum has a proper affine
hull, that hull must be exactly the even half; otherwise
some even location would be outside the hull. Thus it has
dimension six. On it A=2B with B the integer Walsh transform
of the centered six-dimensional spatial row. A spectral
basis of size seven has peak 27 for B, so |A|≥54 exceeds the
eight-term cap 42. It remains to treat size eight, a signed
six-dimensional affine basis plus one extra spectral point.

On the even half T is a multiple of four and the equation
modulo eight gives B odd. Normalize the six-dimensional basis
signs and coordinates. Either sign of the extra point is
included, with its Hamming weight running from two to six.
Every negative-extra normal form has an even coefficient
and therefore is impossible. In the positive forms the replay
computes B and the affine sign
```
L(y) = sign(B(y)) f(|B(y)|),
f(3)=f(15)=+1, f(1)=f(5)=f(9)=f(13)=−1.
```
The value and the property that L is affine are preserved
under undoing the coordinate and sign normalization
(the latter changes B by an overall or character sign).
For every permitted value of B and every even n, if the
palette is satisfied then σ=L·(−1)^bit1(n), where bit1 is
the second least significant bit. This is checked by the
same scalar replay. On the odd half A=0, so the palette
forces σ=(−1)^bit1(n) directly. Thus σ has this form on the
whole seven-dimensional frequency space, with an arbitrary
affine factor on the even half only.

Now normalize the **spatial** correction set, independent
of the preceding normalization of B: it is a basis of eight
or a basis of seven plus one extra with dependency size four
or six. Translating, changing linear coordinates, and
multiplying the eight coefficients by an affine sign
normalize the basis signs; the dependent point can have
either sign. Such sign changes correspond to translating the
frequency variable and a possible common sign, so the
phase equation still has the indicated form. Enumerate
every affine factor on the even half by all 256 affine
signs on the full seven-dimensional space (a twofold cover).
Only quadratic phases of polar rank six can occur.

For each surviving phase, compute its seven-dimensional
integer Walsh transform W. Its support is an affine
hyperplane and its nonzero entries are ±16. An
eight-dimensional quadratic extension is bent exactly when
its character shift l takes that support to the complementary
half; its affine sign constant z may be either sign. At an
unpaired correction position x the required signed coefficient
is checked by W(x)+zW(x+l) or W(x)−zW(x+l), divided by 16,
depending on that site's actual spatial lift. In the
independent case choose the common complement through all
eight sites. In a dependent case the XOR of the lift bits
on the projected dependency must be one, because the
original eight flips are affinely independent. The exact
replay allows every assignment satisfying that parity.
No bent extension passes in any of the five signed cases.

## The final short-code check

The ternary spectral support spans dimension eight, so its
23 distinct points define a 9-dimensional binary affine
evaluation code containing all ones. For each of 255
nonzero linear forms the two weights are its smaller side
and its complement. All smaller sides are 9, 10 or 11,
apart from at most one exception of size 1 through 8.
Second moments and exact dual MacWilliams moments rule
out all 224 possible enumerators. This eliminates the
affine-basis flip shape.

Replays:
```sh
python3 rank-eight-d166-eight-basis-replay.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d166-eight-correction-affine-phase.cpp -o /tmp/eight-affine-phase
/tmp/eight-affine-phase
```
