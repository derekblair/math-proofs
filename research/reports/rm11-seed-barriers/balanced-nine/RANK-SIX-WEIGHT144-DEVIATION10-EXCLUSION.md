# Deviation ten is excluded for rank six, weight 144

This is a computer-assisted partial result on Lou–Xu–Wang
Open Problem 1 (balanced Boolean nonlinearity 242 in nine
variables). It excludes one deviation in the elliptic
rank-six weight-144 profile. It is not Lean verification
and does not exclude the full profile.

Use w for the number of flips among the t=10 deviations,
r for the affine support dimension, m for the number of
low V coefficients, and q for the number of compulsory
nonzero ternary directions in the root mean. As in the
deviation-eight census, affine support representatives
and restricted polar Gram matrices determine the mean
profiles. For each, try every flip marking, every
deletion sign pattern modulo global sign, and all relative
active-mask translates as a relaxation. The scalar program
uses the exact U defect budget 100 - 2(t+m) and at least
two singular zeros, with m+t divisible by 4. The total
weight of the three non-origin V rows is 113 - m/2 - 2w.

The scalar possibilities and exclusions are:

| Flips | Support dimension | Compulsory q | Lows m | Exclusion |
|---:|---:|---:|---:|---|
| 0 | 4 | 16 | 18, 22, 26 | Pure hyperplane; exact V join; transferred row atlas |
| 0 | 5 | 22 | 22, 26, 30 | Exact V joins; marked-tag atlas at 30 |
| 1 | 4 | 24 | 26, 30 | Exact V joins |
| 2 | 3 | 8 | 18 | Pure and mixed hyperplane incidence |
| 2 | 4 | 20 | 22 | Pure hyperplane |
| 3 | 4 | 28 | 30 | Exact V join |
| 5 | 3 | 32 | 34, 38 | Exact V join; sparse-U parity at 38 |

No other flip/dimension pairs pass the scalar relaxation.
The finite affine compression uses verified bijections,
not just cardinality histograms. All signed row joins use
the literal local Walsh projection divided by four, with
complete local low-cost menus and the exact occupied weight.
The pure hyperplane obstruction needs at least twice three
units of surplus, as in the deviation-eight note.

## Two transferred obstructions

The zero-flip dimension-four 26-low bank belongs to the
same exact affine mean orbit as in the
[weight-128 atlas](RANK-SIX-WEIGHT128-DEVIATION10-ZERO-FLIPS-EXCLUSION.md).
Here, too, the three non-origin V weights sum to 100.
That argument uses no U compatibility and so transfers:
its 90,624 magnitude rows (in seven classes) force either
too many interior zeros or too much occupied V weight.

The two-flip dimension-three 18-low bank has one affine
three-flat of active directions. Its seven exterior
hyperplanes consist of one pure plane and six mixed
planes with mean counts -8 (16), -2 (12), -14 (4).
These are exactly the conditions of the
[previous incidence obstruction](RANK-SIX-WEIGHT128-DEVIATION10-TWO-SURPLUS.md).
Each pure-plane row needs an even count of at least two
exterior tags. Each mixed-plane row needs at least one,
and at most one row can have exactly one: otherwise the
two one-tag rows would need at least sixteen magnitude-12
coefficients and only twelve are available. Each exterior
tag lies in four planes. Hence there are at least nine
exterior tags overall, at most ten. No four-low exterior
sector fits that budget because it would waste three units.
The replay checks 12,481 and 59,598 incidence multisets with
nine and ten tags, respectively, and none qualifies.

## Five flips at 38 lows

The origin U row vanishes. At 38 lows the U defect budget
is four; at least two singular zeros and the exact active
mean-zero menus imply no active coefficients of magnitude
four, so all four units are singular zeros. All active
sectors contribute a solitary magnitude 12 across the
three U projections. Singular sectors normally contribute
a solitary 8; a two-zero sector instead supplies two 4s,
and a four-zero sector none. The three ternary U spectral
supports therefore sum to at most 30 and each row has at
most two magnitude-4 coefficients. Some row has at most
ten ternary terms. The exact enumeration through ten
terms, over all possible even occupied weights, finds
only one nonzero magnitude class in this range: eight
8s and no 4s or 12s. The empty case is the zero row.
Thus in either case the small U row's Walsh transform is
everywhere divisible by 8.

For its complementary ternary V row, all magnitudes are
multiples of four in this mean bank. As in the
[32-low flat argument](RANK-SIX-WEIGHT144-DEVIATION8-FLAT32.md),
the two Walsh transforms divided by four modulo two have
the same quadratic part, because the occupied masks are
complementary. The V parity is therefore affine. It must
vanish on all ten mean -14 positions, since those only
permit zero. Those positions span the affine six-space
in every scalar profile, so the parity is identically zero.
Every one of the fourteen mean -10 positions would now
need its nonsingleton menu: the singleton is (4,4,4),
which has odd parity in each row. Fourteen surplus units
are required; only six exist.

## Zero flips in dimension five at 30 lows

The mean orbit has -12 at four positions, -4 at twelve,
0 at six, and -8 at the other 42. An exterior ternary
tag in a row consumes at least two units from the eight
available surplus units, so each row has at most four.
Enumerate 904 marked mean tables through two tags,
11,480 with three, and 111,930 with four. Exact affine
compression leaves 14, 52, and 258 representatives.
The complete signed row atlas on these representatives
gives 18 classes (e,F,T,weight), where e counts exterior
tags and F,T count magnitudes six and ten inside the
22 active positions. The total weight must be 98.
The four -12 positions only have the singleton menu.
On the remaining eighteen active positions the counts
of sixes and tens are, respectively, (0,1), (2,0),
(1,0), (0,0) at surplus 0, 1, 2, 3. Exterior surplus
equals the total number of tags. An exact multiset test
of the 18 classes finds no triple meeting these budgets.

## Replay

With a C++20 compiler run:

- **python3 rank-six-144-t10-partial.py**: complete scalar
  census and all exclusions except the final marked atlas.
- **python3 rank-six-144-t10-r5-marked.py**: that final atlas
  and scalar incompatibility.

Both use the existing exact color-isomorphism compressor and
previously checked row generators. The large signed magnitude
joins may take a few minutes.
