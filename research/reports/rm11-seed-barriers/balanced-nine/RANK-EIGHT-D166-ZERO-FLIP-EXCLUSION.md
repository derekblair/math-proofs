# Zero flips are impossible at rank-eight half-distance 166

In both remaining residue profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
w=0 cannot occur at d=166. This uses a binary second moment,
not a bound from a code table. Other flip counts and both
whole rank-eight profiles remain open. No Lean verification.

When w=0 the integer Walsh transform of h is everywhere nonzero.
Its values have magnitude in {4,12,20,36}. On either frequency
side of any hyperplane it is twice the integer transform A of
the centered ternary half-row. The [half-row rigidity argument](RANK-EIGHT-D170-ZERO-TWO-FLIP-EXCLUSION.md)
forces the ternary support on that side to span all seven
dimensions: proper affine support would make integer A vanish
on the complement of its support hull. An eight-point side
has an integer peak 27 in A, and a nine-point side has peak
at least 36. Both violate |A|≤18.

A side of size 10, 11, or 12 is also impossible: normalize an
affine basis and its signs, sort the seven coordinate rows of
the extra columns, then evaluate the integer transform of the
centered ternary inverse. For every 300 ten-point and 16,320
eleven-point normalized signed rows, at least one |2A| is
outside {4,12,20,36}. The
[1,602,704-row twelve-point replay](rank-eight-d168-twelve-point-zero.cpp)
already verifies the same condition for twelve points.
Thus every side has at least thirteen points.

The scalar relation at d=166 gives m=31. Let E be its
31-point ternary low support. For every nonzero linear
coordinate c on frequency space both sides of the split
have at least thirteen points, hence |H(1_E)(c)|≤5.
This contradicts Parseval:
```
256·31 = sum_c H(1_E)(c)^2 ≤ 31² + 255·25 < 256·31.
```
The new 10- and 11-point normal forms and arithmetic replay
with `python3 rank-eight-d166-zero-flip-replay.py`.

## A small fourteen-flip restriction

At d=166 and w=14, the 14-point flip set also cannot have
affine rank four. Otherwise it is a 4-flat with two points
removed. Its unsigned ternary Walsh support is precisely
the 128-point hyperplane annihilating the difference of the
omitted pair. Indeed away from the annihilator of the
4-flat it is minus the two-point transform, while on that
annihilator its magnitude is 14. These require 127 nonzero
pair sums inside the hyperplane. The m=17 low support
spans and meets both cosets, so at most binomial(16,2)=120
unordered pairs can contribute those differences. This
does not exclude affine ranks above four.
