# Eight flips with a unique four- or six-point dependence are impossible at d=166

This excludes two of the three affine rank-six shapes in both
unresolved rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The eight-point circuit and affine ranks four and five remain
at eight flips. This is a written proof with exact finite replays,
not a Lean proof.

## A uniform projection bound

Suppose a pairing direction collapses at most one pair of
flip sites. If all eight sites remain unpaired, also require
their projected XOR to be nonzero. Then both spectral sides
contain at least nine points. We prove this independently
of the affine rank of the flip set.

For a full-rank small side the spectrum is an affine basis
of size eight. It forces T=3 or 7 at all eight frequency
basis peaks in 2A−6T=σb. The [unpaired check](RANK-EIGHT-D166-EIGHT-FLIP-FLAT-EXCLUSION.md)
has already excluded this when every occupied correction is
unpaired. With one paired correction, three terms cannot
achieve 3 over a full affine basis and the five-term
[weight argument](RANK-EIGHT-D166-EIGHT-FLIP-PAIR-DIRECTIONS.md)
still applies. In the seven-term case, allow the paired
site at any zero of a with either sign; at the other six
sites the sign must match a. The exact replay no longer
assumes that these seven sites are affinely independent:
it enumerates 5,040 and 129,150 pointwise magnitude joins
for zero and two initial negatives respectively, yielding
5,040 and 108,990 quadratic phases. It lets every unpaired
site choose its outer spatial lift independently, only
requiring that the two lifts of the paired slot share the
specified sign. No bent extension survives. Eight terms
cannot satisfy the odd peak palette.

In deficient rank, short corrections of at most four
sites force full rank, and odd correction counts forbid
zeros of A. For six corrections, their distinct sites have
affine rank at most five. If their rank is at most three,
the low-rank lemma forces full spectral rank. If they are
independent, with no paired slot choose the complement
through their original lifts; the previous exact join
excludes small sides. With one paired slot the rank-six
six-term join excludes size eight already by the inverse
sign screen, and size seven is beyond the peak cap.
For rank four the unique dependency has length four or
six. In the six-circuit the phase proof never imposes
sign agreement of a with the correction, so still applies.
For a plane and two exterior sites, a deficient hull
forces invariance of a up to sign in the direction of
their difference. If one exterior is the paired slot,
then a vanishes at that point and hence also at the other
(unpaired) exterior, a contradiction. If neither is paired,
the signed terms cancel on the A-zero half as before:
the remaining plane cannot produce the necessary rank
on that six-dimensional half.

It remains to treat a deficient side with eight corrections.
As in the [affine-basis proof](RANK-EIGHT-D166-EIGHT-FLIP-AFFINE-BASIS-EXCLUSION.md),
put n equal to the count of negative signed-character
terms. Its parity is nonconstant since the XOR is
nonzero. The hull must be the even half; size seven is
beyond the cap, so only size eight on a rank-six hull
remains. The exact scalar replay in that proof shows
that the phase is bit1(n) on the odd half and differs
from bit1(n) by an affine factor on the even half.
Nothing in that scalar calculation assumes a rank
for the correction set.

Normalize the eight spatial correction points by an affine
basis and all distinct remaining points, using each possible
additional sign and all affine factors on the even half.
This time the possible ranks range from three to seven.
If W is the Walsh transform of the side phase, a bent
extension has the same sign on both outer spatial lifts at
every x for which W(x) is nonzero. Therefore W(x) must be
16 times the correction sign at every occupied x in its
support, a necessary condition even allowing arbitrary
unpaired lifts. In ranks five, six and seven there are
115,200, 21,504 and 256 quadratic phases of polar rank six
(counting multiple affine normalizations); none passes
that necessary condition. Lower ranks give no such phase.
This proves the uniform bound.

## Counting the directions

For eight points of affine rank six, there is exactly one
nonempty affine dependence, of length four, six or eight.
If its length is six, repeated pair differences are
impossible (two different pairs giving the same
nonzero difference would make a four-point dependence).
Its total XOR is nonzero because the two sites outside
the dependence are distinct. Thus the bound applies in
every nonzero direction except possibly the total XOR
direction: this is the only direction in which the projected
XOR could vanish. If the unique dependence has length four,
its four sites form a plane and its three nonzero pair
directions are the only directions with two collapsed
pairs. The total XOR of all eight sites is nonzero;
otherwise all eight would be a second dependence. This
leaves at most four exceptional directions.

At d=166 there are 23 distinct ternary spectral points
of full affine rank eight. In their binary affine
evaluation code the 255 nonzero linear forms have
smaller-side weights 9, 10 or 11 apart from at most
four exceptions of size 1 through 8. A direct
MacWilliams moment check rules out all possible
enumerators, including the 12,390 second-moment
candidates with exactly four exceptions. Hence neither
the unique four-point nor the unique six-point
dependence can occur.

Replays:
```sh
c++ -std=c++20 -O3 rank-eight-d166-eight-correction-free-phase.cpp -o /tmp/eight-free-phase
/tmp/eight-free-phase
c++ -std=c++20 -O3 rank-eight-d166-eight-side-seven-one-paired-free.cpp -o /tmp/eight-paired-free
/tmp/eight-paired-free
python3 rank-eight-d166-four-small-directions.py
```
