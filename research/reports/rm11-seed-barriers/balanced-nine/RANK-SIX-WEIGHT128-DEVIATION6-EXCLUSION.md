# Rank-six weight 128: deviation six is impossible

The [balanced nine-variable nonlinearity 242 question](https://arxiv.org/abs/2610.17897)
has an outstanding rank-six, weight-128 residue. This note
excludes its deviation-six branch by written reductions and
solver-free integer replay. It does not settle the entire
residue or give end-to-end Lean verification.

The [deviation-six reduction](RANK-SIX-WEIGHT128-DEVIATION6.md)
and [geometric screen](RANK-SIX-WEIGHT128-DEVIATION6-GEOMETRY.md)
leave only the two-deletion/two-flip root with thirty lows.
The [ten-C screen](RANK-SIX-WEIGHT128-DEVIATION6-C10.md)
requires at least one changed H sector and C-low counts
a permutation of (2,2,2) or (2,2,4).

## Projected row constraints

As in the preceding screens, the unchanged hyperplane C
supplies the five-variable pair table g, with magnitude-two
spectrum at r_C locations and magnitude six elsewhere. Its
complementary pair table k has unit magnitude on the unit
sites O of g, vanishes on the double sites D, and can be
zero or double on the zero sites Z. The three non-origin
spatial row weights sum to 92. For a row of weight w, with b
eights and u zeros on G, c twelves on H, and H ternary
energy d in units of sixteen, the energy identity is
4w = 88 - 2r_C + 3b + 9c + d - u.

The G means are -10 and -6. Each of their sixteen sectors
needs at least one low. A two-low G sector adds a zero to
two rows and does not change the total count of eights.
A three-low sector adds a zero to one row and removes one
eight. A four-low sector adds a zero to every row and
removes an eight. With n2, n3, n4 sectors of those types,
the surplus used on G is n2+2n3+3n4. All these statements are
checked directly on the four entries of each sector, using
the integer alphabet Y = -14,-6,2,10.

On H only the twelve mean--2 sectors can have lows. A clean
one contributes a single magnitude twelve. A changed sector
with 2, 3 or 4 lows instead contributes one of the
permutations of (0,4,8), (4,4,4) or (0,0,4), respectively.
After the G baseline, at most eight lows remain outside C,
so at most four H sectors can change.

## Lifting the residue masks

For a given row project k onto H by pairing along a nonzero
spatial direction p. The resulting sixteen-entry integral
table P has unnormalized four-variable Walsh coefficients
equal to the H row divided by four. The torsion-free local
calculation uses ordinary integer sums; reduction modulo
three is used only to locate the nonzero residues of P.
Let l be the number of magnitude-one or -two coefficients.
For l=0,1,2 the replay adapts the preceding pair atlases to
the enlarged G-zero budget. For l=3,4 the residue masks are
exactly the supports of sums of l distinct signed characters
over F_3. Frequency translation, a global sign, and spatial
translation give the normalized enumeration. An independent
loop over all supports and all signs checks equality of the
mask families, not just their counts (140 and 981).

On an active p-pair the possible magnitudes of P are 1 from
OD/OZ, 2 from OO/DZ, and 2 or 4 from ZZ; DD is forbidden.
DZ uses an occupied zero site, OZ can use one, and ZZ uses
one or two. On an inactive pair OD is forbidden, OZ gives
magnitude three with one occupied zero site, and the other
types yield zero. Inactive ZZ can use zero or two sites.
These are necessary rules from the magnitudes 0,1,2 of k.
The replay enumerates weights with these occupancy rules
and combines the norm of P with d+9c by Parseval. The
three- and four-term row atlas relaxes signed Fourier constraints,
so an empty aggregate still excludes the original case.

The integer combination of row tuples has only two relaxed
survivors, both with C allocation (2,2,4) and three two-low H
sectors. Each requires a row with l=3 and d=12, namely
three magnitude-two Walsh coefficients of P. Translate the
three frequencies into {0,a,b}, multiply by a global sign
and translate spatially to make all three coefficients +2.
The fourth coefficient on the plane {0,a,b,a+b} is 0 or
±3. Yet the sum over that frequency plane is divisible by
four for every integral P: it is four times the sum over
the orthogonal spatial plane. None of 6, 6-3, 6+3 is
divisible by four. This excludes both relaxed survivors.

Replay with Python 3 and C++20:
`python3 rank-six-t6-m30-c68-screen.py`.
The two older C10 source atlases and the accompanying
`rank-six-t6-m30-high-h.inc` must be in the same directory.

Together with the earlier t=0,2,4 exclusions, this leaves
only even deviations 8 through 20 in the weight-128
rank-six residue. The separate rank-six weight-144 and
rank-eight residues are not affected.
