# Rank-eight half-distance 168 is impossible

The last seven-flip shape at d=168 in both rank-eight quadratic
profiles of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4)
is a six-point affine circuit plus a point outside its span.
This report excludes it. Together with the earlier exclusions
and evenness, both remaining profiles require d≤166.
Neither full profile is resolved; no Lean verification.

## Every cut in the circuit span has smaller side eight or ten

In the [quotient census](RANK-EIGHT-D168-RESIDUAL-FLIP-SHAPES.md),
the rank-five seven-point supports have a unique affine
dependency, of length six. Translate so the circuit C lies in
a linear 4-space V and write p for the exterior flip point.
There are no four-point affine dependencies in C, so its
fifteen unordered pair differences are distinct and cover
V minus zero. For every pairing direction c≠0 in V, exactly
one flip pair collapses in the projection; the other five
points are unpaired. The two signed correction words on the
frequency sides thus partition the six projected flip slots.
Each projected unpaired slot contributes to one correction,
and the paired slot also contributes to one: the sum and
difference of the two flip signs divided by two give a sign
and a zero.

Retain the [integer half-row identity](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md)
```
2 A - 6 T = sigma b,     b in {12,-4,-20,-36},
```
with A the integer transform of the centered ternary half-row,
and T the transform of its correction. For correction size
at most four the rank lemma forces full affine rank seven.
For size five A has no zeros, since T is odd but a zero
requires |T| two or six; a proper affine hull is again impossible.
For size six the correction uses every projected flip, and
their XOR is nonzero because the projection of p is outside
the projected circuit span. At an A zero, |T| two or six
requires an even negative-sign count among the six terms.
This happens at exactly 64 frequencies, since the XOR is
nonzero. The affine rank of the half-row's ternary spectrum
is therefore at least six. If the side has size seven, it
must be the affine basis of a 6-flat. Its centered inverse
integer Walsh peak is 27 in six variables, doubled to 54
in seven. But the identity above bounds |A|≤36. Thus every
side has at least eight low frequencies.

A side of size nine with at most five correction terms is
impossible: its affine rank is seven, its normalized integer
peak at least 36 by the earlier twelve normal forms, and its
cap is at most 18+3·5=33. If the correction uses all six terms,
the other side has zero correction and size 12 (m=21).
It has full affine rank seven. Normalize its signed affine
basis and enumerate the four extra columns up to coordinate
row permutation. The C++ checker exhausts 1,602,704 signed
normal forms, and each violates |2A| in {4,12,20,36} somewhere.
Thus side size nine is impossible in either case.

## The quotient histogram is one heavy cell and fifteen singletons

Project the low spectrum onto V*, and let v be its sixteen
occupancies. Every nonzero direction c in V has smaller
side eight or ten, so its coefficient S(c) in the Walsh
transform of v has magnitude five or one. Since H(1_F)
is nonzero modulo three on the sixteen characters trivial
on V (its circuit term is six and the outlier contributes a
sign), fifteen quotient-zero differences are required.
The same Parseval argument as in the
[two-plane exclusion](RANK-EIGHT-D168-SEVEN-FLIP-TWO-PLANE-EXCLUSION.md)
forces |S(c)|=5 for all c≠0. By Walsh inversion,
16 v(y)≡21 (mod 5), so every occupancy is 1 modulo 5.
They total 21, hence one occupancy is six and the other
fifteen are one. Translate the low spectrum so the heavy
cell is quotient zero; pair sums are unchanged.

The six points in the heavy cell must supply all fifteen
nonzero differences of the 4-dimensional annihilator of V;
each such difference occurs exactly once. For any nontrivial
character on that annihilator, this implies the squared Walsh
sum on the six points equals 6+2·(−1)=4. In particular the
outlier character y↦(−1)^(y·p) splits them four to two.
Write M for the sign on the four-point majority.

## Too few pairs with the required outlier sign

For any nonzero quotient difference t in V*, normalize C
to 0, four basis vectors and their sum. Its unsigned Fourier
sum at t of weight j is 5−2j+(−1)^j, so equals +2 for
j=1,2 and −2 for j=3,4. Adding the outlier character,
the ternary Walsh transform is nonzero exactly at the eight
lifts with outlier sign r(t)=−sign(H(1_C)(t)).
Extend r(0)=+1. On V* this is the quadratic sign
r(t)=(−1)^(j(j+1)/2), with nonsingular polar form (off-diagonal
entries one, diagonal zero).

Over t, one pair block comes from the six heavy points and the
singleton in cell t; it yields six distinct directions. The
other seven pairs join distinct singleton cells. If the six
directions hit only two required lifts, at least six singleton
pairs must cover the six missing required lifts, and at least
four must cancel the four otherwise unique undesired lifts.
They cannot do both with seven pairs. Hence the heavy block
must hit four required lifts, and the singleton in cell t
must have outlier sign M r(t).

Consequently the seven singleton pairs over any nonzero t
have outlier signs r(s)r(s+t) for unordered pairs {s,s+t}
with s not 0 or t. By nondegeneracy, exactly eight of the
sixteen s obey B(s,t)=0, where B is the polar form of r.
Both s=0,t are among those eight; removing them leaves six
ordered s, or only **three** singleton pairs with the required
sign r(t). But four required lifts remain uncovered by the
heavy block. This is impossible, and closes the last d=168
shape.

```sh
python3 rank-eight-d168-circuit-plus-point-replay.py
c++ -std=c++20 -O3 -Wall -Wextra rank-eight-d168-twelve-point-zero.cpp -o /tmp/d168-twelve
/tmp/d168-twelve
```
