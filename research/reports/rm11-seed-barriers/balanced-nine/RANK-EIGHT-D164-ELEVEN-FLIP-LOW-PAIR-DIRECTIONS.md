# Seven low-pair directions are mandatory in the eleven-flip branch

This narrows one remaining branch of the
[balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4).
It does not close the branch and is not Lean-verified.

## A global pairing budget

Let F be the eleven flip sites. For nonzero direction v, let
p(v) be the number of unordered pairs in F whose XOR is v.
These are exactly the collapsed pairs for the v-projection.
Counting the 55 unordered pairs, and then XORing their
differences, gives
```text
sum over v of p(v) = 55,
XOR of v with p(v) odd = 0.
```
The second identity counts each site ten times. There are
at most 26 directions with p(v)≥2: 28 would exceed the
budget, and if there were 27, subtracting 2 at each leaves
only one unit, so exactly one nonzero direction would
have odd p(v), impossible.

The [23-point affine-code check](RANK-EIGHT-D164-ELEVEN-FLIP-SMALL-SIDE-REDUCTION.md)
requires at least 33 directions with an eight-site side.
Thus at least seven of them have p(v)≤1. A full-rank
eight-site side with seven corrections requires at least
two occupied paired sites, so it is irrelevant to an
exclusion that treats all the remaining low-pair cases.

## Reduced target on the opposite side

Let k be the correction count on the eight-site side.
The opposite side has 15 spectral sites and correction
count k'=11−p−k. If the small side has full rank, the
opposite centered spatial weight is 54−3p. The necessary
opposite targets are:
```text
small side       p      k'     opposite spatial weight
full rank k=9    0      2      54
full rank k=9    1      1      51
full rank k=11   0      0      54
deficient k=10   0      1      depends on small side
deficient k=10   1      0      depends on small side
```
For a deficient k=10 side with nonzero correction XOR, the
signed-basis-plus-extra normal forms have small centered
spatial weights 58, 82 or 94. Applying the exact sum
128+11−3p gives opposite targets 81, 57 or 45 when p=0,
and 78, 54 or 42 when p=1. This statement does not assign
those weights to the deficient zero-XOR case.

## All these opposite supports have full affine rank

Write the opposite palette as 2A−6T=σb with
b∈{12,−4,−20,−36}; the quadratic σ has polar rank six
in dimension seven. If the spectral support is contained
in a proper affine hull, A vanishes off that hull: it is
the lifted Walsh transform on the hull, with a factor of
two for each missing dimension. When k'=0 the palette
has no zero, and when k'=1 the magnitude 6 is forbidden.
Both force full rank.

For k'=2, T is the sum of two signed characters at distinct
locations. Its nonzero set is one affine half, on which it
equals twice a signed character. Since A=0 implies T≠0,
the complementary half lies in the spectral hull. If the
hull were proper it would equal that complementary half.
On the other half the palette at A=0 forces σ=−T/2:
among ±12 only +12 is in the palette. That would make the
quadratic phase affine on a hyperplane. Restricting a
rank-six polar form to a hyperplane can drop its rank by
at most two (delete one row and one column in an adapted
basis), giving a contradiction.

## Correction locations from the spatial support

Every palette value gives
```text
A(y) − 3T(y) ≡ 2 (mod 4).
```
Let S be the nonzero sites of the centered ternary row a,
and C the correction locations. Subtract the congruence
at y=0. The difference in each signed-character sum is
minus twice a signed sum over the sites with dot product
one with y. Dividing by two and reducing mod 2 cancels
all signs, giving XOR(S)=XOR(C). At y=0 the congruence
also implies |S|≡k' (mod 2).

In particular, a singleton correction is fixed at XOR(S);
a two-site correction must be of the form {x,x+XOR(S)},
with nonzero XOR(S). The exact phase is then fixed by
the signed palette at every frequency. These restrictions
can screen signed 15-point normal forms without
enumerating arbitrary correction sets. The resulting
finite exclusion is not claimed here.
