# The thirty-low deviation-six case needs lows in H

In the last remaining deviation-six profile at rank-six
weight 128, at least one H sector has lows, and the thirty-low
allocation has at most ten lows on the unchanged hyperplane C.
This extends the
[geometric screen](RANK-SIX-WEIGHT128-DEVIATION6-GEOMETRY.md).
It is not a full exclusion or a Lean result.

Keep G,H,C and the two nested spatial pair projections from
that screen. In each non-origin row let r be its C-low
count and let c be the number of magnitude-twelve entries
on H. The three row weights sum to 92. Each r is even and
at least two.

## H clean

When H has no lows, all H magnitudes are zero or twelve.
A row with r=2 has weight 42, since it has exactly two
outside-G ternary positions, both in C. Two such rows
leave weight eight in the third, below even the energy
from its unchanged C directions. Thus the total C count
must be at least ten.

If the C count is ten, the only remaining allocation is
(2,4,4). If it is twelve, the choices with a row having
r=2 are (2,2,8) or (2,4,6), and the only choice not
having such a row is (4,4,4). For a given row write b
for the number of magnitude-eight entries on G, and u
for the number of zero positions there. The earlier
pair-mask relation still holds because H is clean.
The squared energy gives
4*weight=88-2*r+3b+9c-u.
Each surplus low in G gives at most one extra zero in any
one row, so u<=4 in these allocations, and b<=8 as usual.
The exact pair-mask replay gives no r=2 tuple, and for
r=4 only (weight,b,c,u)=(32,4,4,0) or (32,5,4,3).
Thus (4,4,4) exceeds the total weight. Fourteen C lows
were previously excluded, so H cannot be clean.

## Twelve C lows with a changed H sector

Only two surplus lows remain after the sixteen required
in G and the twelve in C. Consequently H has one
mean--2 sector with two lows; every G sector has one.
The changed H sector contributes magnitude four to one
row and eight to a second. Set d=1 or 4 according to
the squared magnitude divided by sixteen, and d=0 for
the third row. There are eleven magnitude-twelve
coefficients left across H, rather than twelve.

For a changed row the second pair projection onto H
has ternary Fourier support one, so each of its
sixteen spatial pair entries is nonzero modulo three.
After its sign character is removed, these entries
belong to {1,-2,4}. Use the masks O,D,Z of unit,
double and zero entries of the outer table g as in
the earlier screen. For a fixed second pair direction,
a D-to-D pair is impossible. An O-to-D or O-to-Z pair
contributes magnitude one; an O-to-O or D-to-Z pair
contributes two. A Z-to-Z pair contributes two or
four, requiring one or two occupied positions.
Here an O-to-Z double is optional and a D-to-Z
double is required. These follow by listing the
possible sums of the two k entries and enforcing
their nonzero residue modulo three.

For each pair-mask and direction, enumerate the number
of occupied Z-to-Z doubles and the optional O-to-Z doubles.
If N2 and N4 count pair magnitudes two and four, then
the one low Fourier magnitude is |16-3N2+3N4|=4 or 8.
The squared pair norm is N1+4N2+16N4=d+9c.
Finally the row energy gives
4*weight=88-2*r+3b+9c+d.

The exact census combines these tuples with the clean-row
tuples. No allocation (2,2,8), (2,4,6), or (4,4,4)
has totals (weight,b,c,d)=(92,8,11,5) and one of each
d in {0,1,4}. Therefore twelve C lows are impossible
even with the one changed H sector.

Replay with Python 3 and C++20:
`python3 rank-six-t6-m30-h-screen.py`.
