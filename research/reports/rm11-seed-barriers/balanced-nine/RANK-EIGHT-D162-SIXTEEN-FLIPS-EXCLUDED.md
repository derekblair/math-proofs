# Sixteen flips are impossible at half-distance 162

This rules out sixteen flips in both remaining rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
Only even counts from zero through fourteen remain at this distance.
This is an exact computer-assisted proof, not Lean verification.

With sixteen flips there are 21 ternary sites. The
[21-point code argument](RANK-EIGHT-D166-TEN-FLIP-NONZERO-XOR-EXCLUSION.md)
requires a side with at most seven sites. Odd correction counts
are impossible on this deficient side, and all counts through ten
are locally excluded, including the paired cases. Thus the small
side has k=12, 14, or 16 corrections.

## Short-side classification

With nonzero correction XOR the spectral hull must be the
six-dimensional occupied half, hence a seven-site affine basis
of spatial weight 86. This allows the corresponding correction
parity on that half. With zero correction XOR, the phase
difference from q0 is supported on the spectral hull. At spectral
rank six the seven-site affine basis gives all odd normalized
values B, which is impossible: the small transform A=2B must
be divisible by four by the palette modulo eight, since T≡2
modulo four. Thus at zero XOR the hull has rank at most five.
The phase is unchanged (q=q0), or at rank five can be flipped
on the whole hull.

The earlier signed-Walsh moment excludes the unchanged k=12
case, bounds |A| by 24 for unchanged k=14, and for unchanged
k=16 bounds |A| by 48 with at most two values exceeding 24.
The normalized signed-spectrum scan then tests the pointwise
palette with that phase or with the flipped phase. For the
nonzero-XOR half, it allows either phase at each frequency,
a safe magnitude relaxation. The surviving possibilities are:
```text
k    phase mode    (size, centered spatial weight)
12   flipped       (6,84)
12   half          (7,86)
14   flipped       (6,84), (7,68), (7,92)
14   half          (7,86)
16   unchanged     (6,48), (6,72), (7,56), (7,80)
16   flipped       (6,84), (7,68), (7,92)
16   half          (7,86)
```
The six-site flipped k=12 case is handled by the
[paired twelve-term replay](RANK-EIGHT-D164-FIFTEEN-FLIP-XOR-DIRECTIONS.md)
if at most three pairs are occupied there. Otherwise there
are exactly four pairs, all occupied on the small side, and the
opposite has size 15, zero corrections and weight 48.

## Opposite-side search

For p collapsed pairs the opposite centered weight is
144−3p−w, where w is the small centered weight, and its
correction count is 16−p−k. Its spectral size is 14 or 15
and its correction count at most four, so it has full
affine rank. Enumerate normalized opposite rows with the
[same affine basis-exchange sieve](RANK-EIGHT-D164-FINAL-EXCLUSION.md),
keeping the needed weight/count targets only. The parity
and scalar screen gives 88,281 rows at size 14 and 2,840
at size 15. It has no zero-correction size-15 row of
weight 48, finishing the exceptional k=12 case.

The exact cut search allows up to p paired sites at centered
zeros, with either sign. Each unpaired correction must
match the inverse sign. Each paired correction must have
its sign in the nonzero Walsh support; for an unpaired one
we impose agreement whenever that support is nonzero.
Singleton locations are fixed by spatial-support XOR. For
ambiguous targets the replay allows the largest pairing cap
from any applicable row, which only enlarges the search.

At size 14 the only opposite count/weight targets with any
necessary sign-pin passes are (0,76), (1,73), and (2,76).
All require the small flipped shape of weight 68.
At size 15 only (0,96) passes, requiring the small unchanged
size-six, rank-three shape of weight 48.

## The last three possibilities

For small weight 68 and k=14 the peak B=13 forces T=14, so
all fourteen correction terms are positive there. At the
six frequencies with B=−5 the palette requires ten or
twelve negative terms each. On every allowable spatial
site (positive inverse sign at the peak, or a zero with
the paired sign) a term can switch sign at at most four of
those six frequencies, by the exact normalized scan. Thus
at most 56 negative incidences are possible, fewer than 60.

For small weight 68 and k=16 there are no paired sites.
The opposite zero set has size 52 and is contained in the
small centered support: a zero on that side can only occur
at an originally unflipped location of nonzero small row.
The small centered support is a union of 17 cosets of a
two-dimensional period subspace, since its spectral hull
has rank five. For all 504 opposite size-14 zero-correction
scalar shapes of weight 76, enumerate the 2,667 two-spaces.
No zero set can occupy as few as 17 cosets: the smallest
occupancies are 19 in 318 shapes and 20 in the other 186.
This excludes the opposite (0,76) target.

For small weight 48 and k=16, the small row is the lift of
three nonzero points in a three-dimensional quotient.
Consequently its support lies in an affine hyperplane, and
again the entire opposite zero set must be contained there.
But for all 543 rank-six zero-correction opposite shapes
at size 15 and weight 96, the opposite zero set itself
affinely spans dimension seven. This excludes the last target.

```sh
python3 rank-eight-d162-sixteen-small-shapes.py > /tmp/sixteen-small.out
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d162-sixteen-opp14-15.cpp -o /tmp/sixteen-shapes
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d162-sixteen-opp14-15-cuts.cpp -o /tmp/sixteen-cuts
/tmp/sixteen-shapes 6 4 > /tmp/sixteen-14.in
/tmp/sixteen-shapes 7 4 > /tmp/sixteen-15.in
/tmp/sixteen-cuts 6 < /tmp/sixteen-14.in > /tmp/sixteen-14.out
/tmp/sixteen-cuts 7 < /tmp/sixteen-15.in > /tmp/sixteen-15.out
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d162-w16-w76-zero-quotients.cpp -o /tmp/sixteen-quotients
/tmp/sixteen-quotients < /tmp/sixteen-14.in > /tmp/sixteen-quot.out
python3 rank-eight-d162-sixteen-opp-audit.py /tmp/sixteen-14.out /tmp/sixteen-15.out /tmp/sixteen-quot.out /tmp/sixteen-15.in /tmp/sixteen-small.out
```
