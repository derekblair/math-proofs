# The eight-deletion affine flat with 36 lows is excluded

This is part of the rank-six weight-144 profile of the balanced
nine-variable NL-242 question. It uses a finite exact replay, not a
Lean proof. The 32-low flat needs a separate argument.

In the case with eight deletions of affine rank three, the spatial
support is a full affine 3-flat. Its polar restriction has rank zero
or two. A rank-two restriction of a three-variable quadratic has two
linear radical phases, with Walsh spectrum of magnitude four on four
out of the eight dual characters and zero elsewhere. After lifting
back to the 64 sectors, exactly 32 means are ternary-active. Thus the
remaining eight-active-sector branch has isotropic support. An affine
change and an ambient polar isometry can take it to the linear support
spanned by coordinates 0, 2 and 4; all phase possibilities in the
active quadratic mask are allowed as translates.

With 36 lows, the available U defect cost is 12. The exact scalar
check enumerates 128 deletion sign patterns modulo a common sign,
and 64 relative translates of the active quadratic. Every surviving
pattern has root U magnitude 8 on an affine 3-flat F, zero elsewhere,
and has these sector populations:

| Type | Root magnitude 0 | Root magnitude 8 |
|---|---:|---:|
| Singular | 24 | 4 |
| Active | 32 | 4 |

At least two singular zeros are required. On the four active
root-8 sectors the least-cost non-origin local triple is (4,4,4)
of cost two; the only alternative is (0,0,4) of cost four. Therefore
at most one such sector uses the alternative, and every row has
three or four fours on F. No active root-zero sector can incur a
positive cost: that costs at least four, and the mandatory eight
and two singular zeros would already leave only two. Those 32
sectors each contribute just one 12. Singular root-zero sectors
usually contribute one 8; a cost-two replacement gives two fours,
and cost four deletes the eight without adding fours. Singular
root-eight sectors give only zeros in the three rows.

Consequently the sum of the three ternary Walsh-support sizes is
at most 38: it is at most 38 with two cost-two singular replacements,
or 35 with a single cost-four replacement or one high-cost active
root-eight sector. A row has support at most 12, where support counts
actual nonzero coefficients modulo 3, i.e. magnitudes 4 or 8.
Its number of fours is between three and six. Its occupied weight
lies in [14,48]: the V row has 56 outside positions with magnitudes
2 or 6, only eight interior positions with magnitudes at most 10,
and at most 28 exterior tags in total. Their V weights therefore
lie between 18 and 44, even before requiring even weights. U and V
have complementary spatial occupations.

## Replay

Run **python3 rank-six-144-t8-flat36.py** alongside the C++ file
**rank-six-144-t8-flat-placement.cpp**. The census enumerates every
signed ternary spectrum of support size up to 12 up to an affine
basis change and multiplication by an affine sign character. The
basis positions can all be made positive, because their signs
determine an affine character. The remaining support and signs
are explicitly enumerated. Inverse Walsh over F3 reconstructs
the original ternary row uniquely; integer Walsh checks its actual
magnitudes. The spatial support parity filter is necessary because
the integer Walsh spectrum is a multiple of four.

For each remaining row, enumerate all 11,160 affine three-flats.
F must disjointly avoid the eights and twelves, contain three or
four fours, and meet the active quadratic in an affine half of F.
Every four outside F is singular. Every eight is singular and
every twelve is active. For each prospective F and one of its
14 affine halves, these conditions are linear equations in the
22 coefficients of a six-variable Boolean quadratic (include its
constant). The solver eliminates by pivots and enumerates the
remaining free coefficients; a solution must have weight 36.
This procedure relaxes compatibility with the other two rows and
with the precise V occupation, so the absence of even one row
is an obstruction. There are no placements for sizes 1 through
12. At size 12 the enumeration checks 148,764,352 signed
normalized supports and replays the integer Walsh transform on
9,278,115 of them after the spatial parity filter.
