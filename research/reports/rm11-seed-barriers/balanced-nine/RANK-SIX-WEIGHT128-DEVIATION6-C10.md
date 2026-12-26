# The thirty-low deviation-six case has six or eight C lows

The [H-screen](RANK-SIX-WEIGHT128-DEVIATION6-H-SCREEN.md)
left at most ten lows in C and at least one H sector with
lows. Ten C lows are excluded below. Thus the remaining
C allocations are permutations of (2,2,2) or (2,2,4).
This is an exact restriction, not Lean verification.

After sixteen required lows in G and ten in C, only four
surplus lows remain. The possible C allocations at ten
are (2,2,6) and (2,4,4). A changed H sector of mean -2
has either two lows (projections 0,4,8), three lows
(4,4,4), or four lows (0,0,4), in absolute value.

## One changed H sector

Reuse the earlier clean-H and single-term H pair-mask
checks, allowing zeros in G. If b counts G eights, c
counts H twelves, u counts G zeros, and d is the squared
H low magnitude divided by sixteen, then the required
row relation is
4*weight=88-2*r_C+3b+9c+d-u.

For two H lows the two surplus G lows produce either
total (b,u)=(8,4) or (7,1); the three d values are
0,1,4. For three H lows there is one surplus G low,
so total (b,u)=(8,2), each row u<=1, and d is 1
in every row. For four H lows G is unchanged, with
total (b,u)=(8,0), and d is 0,0,1. In all choices the
weights sum to 92 and c sums to eleven. The exact
pair-mask atlas has no matching three tuples for either
C allocation.

## Two changed H sectors

Both H sectors now have two lows. G is unchanged,
so b sums to eight. The H twelves sum to ten. Across
all rows there are four ternary positions on H with
d totaling ten. Each row has zero, one or two such
positions. For a two-term row, its H pair table is
nonzero modulo three on exactly one affine half of the
four-dimensional pair domain and zero modulo three
on the complementary half. This is the inverse of
two signed characters in four variables.

Use the five-variable C lift masks O,D,Z (unit,
double, zero), and the secondary spatial pairing
direction p. On the active half of eight pairs, the
rules of the earlier single-term check apply.
On the other half an O-to-D pair is impossible,
an O-to-Z pair forces the Z position occupied with
magnitude two and gives pair magnitude three, a
D-to-Z pair forces the Z position zero, and Z-to-Z
pairs choose both or neither, giving pair value
zero. O-to-O and D-to-D also give zero there.
These rules are just the small integer pair sums
subject to their residue modulo three.

On the active half, after removing one of the two
ternary characters, the entries are 1,-2,4. If
their sum is L, the two selected coefficients have
magnitudes |L+R| and |L-R|, where R is a signed sum
of the magnitudes three on the inactive half.
The replay checks all possible R values, required
magnitudes four or eight, and the exact pair norm
d+9c. It relaxes optional occupancy on inactive
Z-to-Z pairs, so absence of a tuple remains conclusive.

Combining the clean, one-term and two-term options,
neither C allocation allows aggregate
(weight,b,c,d,number of H terms)=(92,8,10,10,4).

Replay with Python 3 and C++20:
`python3 rank-six-t6-m30-c10-screen.py`.
