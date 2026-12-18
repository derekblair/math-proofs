# Nine flips are impossible at half-distance 164

This excludes the nine-flip branch in both remaining rank-eight
profiles of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
At d=164 only flip counts 1, 3, 5, and 7 remain. The argument
uses exact checks, not Lean verification or a solution of the
whole problem.

There are at least [31 nine-site directions](RANK-EIGHT-D164-NINE-FLIP-SIZE-EIGHT-EXCLUSION.md),
of which at least thirteen have at most one collapsed flip pair,
since the nine flips have only 36 unordered pair differences.
Fix one direction with at most one pair, and call its nine-site
side the small side. The opposite side has 16 spectrum sites.

## Full rank

The [nine-correction argument](RANK-EIGHT-D164-NINE-FLIP-SIZE-NINE-ALL-CORRECTIONS.md)
already excludes transferring all nine corrections to the small
side. For the other counts, the full-rank shape replay takes
each signed affine basis plus an extra site and checks all
scalar palettes and the two possible constant terms of the
negative-count parity. Only these shapes remain. Here e is
the weight of the extra point, s its sign, and w the small
centered spatial weight.

| k | e | s | w | Largest magnitude of A |
| ---: | --- | --- | ---: | ---: |
| 6 | 2 or 3 | − | 84 | 36 |
| 7 | 4 or 5 | + | 81 | 39 |
| 8 | 2 or 3 | − | 84 | 36 |
| 8 | 4 or 5 | − | 90 | 42 |

Reverse the common signs in the even k cases to make the
displayed peak negative. Its scalar equation forces every
term negative except for k=8, e=2 or 3, when there is exactly
one positive. In particular the maximum number of occupied
paired correction slots here is one. The exact cut search
chooses the lone positive when needed, and selects negative
terms from the sites with the proper centered inverse sign
or from its zeros, taking at most one zero. A zero represents
a paired site and requires nonzero W there. The pointwise cut
predicates, rank and pin conditions are the same as in the
nine-correction search, with this extra quota.

Let k', j', and w' be the opposite correction count,
number of paired corrections and centered spatial weight.
Let f' be the signed opposite correction row, so
B'=A'−3T'=H(a'−3f'). The effective spatial energy is
w_eff=w'+3k'+6j': at an unpaired correction a'=f',
and at a paired correction a'=0. The signed palette
of B' is the same as that of A' in the zero-correction
case. Also B'≡A' modulo three. The same Parseval calculation
therefore requires correlation
```text
sum((a'−3f') W')/16 = 72 − (2/3)(16+w_eff).
```
Its maximum is no more than |Z∩supp W'| minus the number of
unpaired small corrections in supp W', using the previously
proved negative sign at those positions. A small paired
correction lies outside supp W'. Opposite correction sites
in supp W' have f'=W'/16 and contribute −2 if unpaired or
−3 if paired, so ignoring this loss is safe. The replay
uses the exact possible tuples: if p is the number of
collapsed pairs and j the small occupied paired count,
w'=137−3p−w, k'=9−p−k, and j'=p−j.

| k | e | Scalar rows in each shape | Sign-pin passes in each shape | Opposite-budget passes |
| ---: | --- | ---: | ---: | ---: |
| 6 | 2 or 3 | 44,280 | 0 | 0 |
| 7 | 4 or 5 | 337,140 | 24,840 | 0 |
| 8 | 2 or 3 | 4,091,760 | 58,080 | 0 |
| 8 | 4 or 5 | 0 | 0 | 0 |

## Deficient rank with six corrections

The [deficient nonzero-XOR screen](RANK-EIGHT-D164-NINE-FLIP-DEFICIENT-NONZERO-XOR.md)
leaves only zero correction XOR. A six-site set of zero XOR
is a circuit: a proper dependence would have size four and
leave a two-site dependence, impossible. The rank-five and
rank-six hull argument in the
[six-circuit proof](RANK-EIGHT-D166-SIX-FLIP-CIRCUIT-EXCLUSION.md)
and its exact replay already exclude a deficient nine-site
side even before testing its spatial correction signs.
They use only the signed palette, affine phase and six
distinct correction sites, so adding a paired site cannot
invalidate that local obstruction. The replay was rerun:
rank five gives zero size-nine magnitude candidates with
the required peak line; rank six gives 1,227 peak-flat
placements and zero feasible rank-six phases.

## Deficient rank with eight corrections

The zero-XOR argument and the
[eight-circuit phase replay](RANK-EIGHT-D166-EIGHT-FLIP-RANK-SIX-CIRCUIT-EXCLUSION.md)
work on the correction set before testing inverse signs.
Affine rank at most three is excluded by the low-rank
argument, rank four by its period, and rank five by the
two-plane replay from the
[complete eight-flip exclusion](RANK-EIGHT-D166-EIGHT-FLIP-COMPLETE-EXCLUSION.md).
In rank six, the correction circuit lies entirely on the
zero half of W, and the actual small phase equals −σ0 on
the active rank-six spectral hull, where σ0 is the
quadratic phase determined by the eight signed corrections.
There can be no occupied paired small site, which requires
nonzero W. Nor can there be an opposite paired site:
if p=1 the opposite count 9−p−8 would be zero. Thus p=0.

On the active hull, write A=2B. Projecting the correction
circuit to the dual of the hull is injective on its affine
span as in the prior circuit calculation: the phase
difference is the hull indicator and changes along the
normal to the correction span, so the hull normal is
transverse to that span. Take the active hull to pass
through zero by shifting frequencies, with the accompanying
common character on the spatial rows. Its inverse a is
then periodic in the hull normal; we can work in six
coordinates on the quotient. Every correction sign matches
that centered inverse sign at its projected site.

Within the hull, |T|=6 on eight frequencies and 2 elsewhere.
The palette with phase −σ0 allows |B|∈{2,6} at regular
points and {6,10,14,18} at peaks. The signed-basis shape
replay finds only weighted extra-site shapes
(x,y)=(15,51),(15,55) up to a coordinate permutation.
Both extra signs are positive. The centered quotient row
has weight 36, and B has one 18, nine −2, 27 of each
of ±6. At B=18 the palette requires T=6, with exactly
one negative term. The replay chooses such a negative
term and seven positive terms from the nonzero
centered sites, and checks circuit rank, XOR and every
scalar frequency. Each shape has 13,608 scalar passes.

## The opposite radical means

Now the opposite row has w'=65, k'=1, and no paired
corrections. It requires correlation 16 by the same
energy identity. The opposite Walsh support is the half
on which all eight small corrections lie. On this half
there are 28 centered zeros of the small row, eight
small corrections with forced negative alignment, and
possibly the singleton opposite correction with
alignment −2 in the effective row. The zeros contribute
+1 except for either one or two sign changes: one if
the singleton lies in this half (18−16=2), two if it
does not (20−16=4). When it is in this half, it occurs
at a nonzero small site outside the eight correction sites.

As before take radical means of B'σ' using only the
effective spatial row in the opposite Walsh support.
The means must all belong to {6,2,−2,−6,−10,−14,−18}.
In six coordinates it is sufficient to take the
opposite phase to be σ0. Its possible restrictions
differ from σ0 only by an affine sign, since the two
side phases have the same polar form. For a nonsingular
quadratic, multiplying by an affine sign equals a
translated quadratic phase up to a global sign.
Consequently, if the Walsh support signs are changed
accordingly, the product of this phase with the Walsh
transform of the aligned effective row just permutes
its mean values. Explicitly, if σ'(y)=cσ0(y+v),
its Walsh signs are multiplied by c times the spatial
character at v. Multiplying the spatial row by that
character translates its transform by v, and the two
factors c cancel. This permits the same fixed alignment
vector to be tested with σ0 alone.

The exact replay checks all singleton positions and
all one- or two-sign changes described above for every
small scalar pass. There are zero mean passes, either
with the singleton in the Walsh support or outside it,
in each of the two normalized shapes. This eliminates
every required low-pair nine-site direction and hence
the nine-flip branch.

```sh
python3 rank-eight-d164-nine-s9-full-shapes.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-nine-s9-k678-cuts.cpp -o /tmp/nine-full
/tmp/nine-full
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d166-six-flip-circuit.cpp -o /tmp/six-circuit
/tmp/six-circuit
python3 rank-eight-d164-nine-deficient-eight-shapes.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-nine-deficient-eight-mean.cpp -o /tmp/nine-mean
/tmp/nine-mean
```
