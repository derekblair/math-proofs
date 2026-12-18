# Complementary Walsh support constrains the high-deviation tail

These are exact necessary bounds in the rank-six weight-144
case of balanced Boolean nonlinearity 242, not a resolution
of the tail or a Lean certificate. Write t for deviation,
w for flips, and z=t-2w for deletions. The root U row is
ternary, with occupied weight z on the six-dimensional
spatial quotient. Its available defect budget is
100-2(t+m), with m>=16, t+m divisible by four, and at least
two singular zeros.

## Small deletion supports

Let J be the integer Walsh spectrum of the signed U root.
Its value modulo four is twice an affine Boolean function:
the linear part is the parity of the occupied first moments.
The elliptic active mask Q has weight 36. Its sign has DC
coefficient -8 and every nonzero Walsh coefficient has
magnitude eight. In particular any affine hyperplane
has 16 or 20 active points.

* **Two deletions.** There are exactly 32 directions with
  |J|=2, forming an affine hyperplane. Such a direction
  costs at least one in a singular sector and two in an
  active sector. Total defect cost is at least 48.
* **Four deletions.** If J mod 4 is nonconstant, the same
  lower bound applies; if it is constantly 2, all 64
  directions cost. Otherwise the support has zero sum and
  is an affine plane. After a sign-character change,
  |J|=4 on an affine four-flat, zero elsewhere. On that
  four-flat the Q-sign sum is at most
  (-8 + 3*8)/4 = 4, by the four characters of its
  annihilator. Thus there are at least six active sectors
  of magnitude four, each costing two in active defects.
  Add the minimum two singular zeros to get 14.
* **Six deletions.** On a mod-four parity half at least
  24 entries have magnitude two, since Parseval
  sum J^2=384 allows at most eight magnitude-sixes on
  that half. At least eight of the magnitude-twos
  are active there, giving cost at least 32. If parity
  is constantly 2, the bound is larger still.
  For parity constantly zero the support has zero sum.
  It has no smaller even relation (a four-point relation
  would make the complementary pair sum to zero). Hence
  it is an affine circuit of rank four:
  0, four basis points and their sum. Its signs can be
  taken positive on the basis and negative on the last
  point. Its |J|=4 positions are the six circuit points
  in the frequency quotient by two dimensions, with
  the other magnitudes zero. This 24-set has DC 24 in its
  indicator's Walsh spectrum; the fifteen nonzero
  frequencies in the quotient dual have magnitude eight,
  and all other coefficients vanish. Thus the Q-sign
  sum there is at most
  (24*(-8) + 15*8*8)/64 = 12.
  At least six positions are active, again giving cost
  at least 14 including two singular zeros.

The first bound rules out two deletions at every t>=10,
and the last two rule out four or six deletions whenever
t+m>=44. The exact support and relative-Q atlas also
gives minimum defect costs 4 at eight deletions and
8 at ten. In particular ten deletions cannot occur
when t+m=48. The signed census regenerates the affine
shapes and every sign assignment modulo affine sign
characters, and checks all 888,832 elliptic quadratic
active masks. A dynamic program takes the least local
cost consistent with the root Walsh spectra and at
least two singular zeros. The results are:

| Deletions | Affine support shapes | Minimum relaxed U defect cost |
|---:|---:|---:|
| 2 | 1 | 48 |
| 4 | 2 | 14 |
| 6 | 4 | 14 |
| 8 | 11 | 4 |
| 10 | 29 | 8 |

"Relaxed" means local U menus are enforced, but global
U and V row compatibility is not. The minimum is used
only as a necessary lower bound.

## All deviations are flips

The exact scalar replay through t=32 rules out this
extreme case at every even t from 22 through 32. The
only scalar survivors are rank five at (t,m)=(22,26);
rank five at t=24 with m=16,20,24; and ranks four,
five or six at (32,16). The first is tight and its
signed row atlas has no triple. At t=24, the active
three-row means are 8 on 12 positions, -8 elsewhere.
The m=16 budget fails the pure exterior plane bound;
at m=20 the two marked orbit checks rule out the
required small row. In the last cases (24,24) and
(32,16), the root U row is zero and has budget four.
The signed sparse-U argument from deviation ten demands
some U row of weight at most eight. But the V entries
have magnitude at most six away from the active set
and at most two on it, so every V weight is less than
56, contradicting complementarity.

## Replay

Run **python3 rank-six-144-u-root-small-budgets.py**
for the universal lower bounds, and
**python3 rank-six-144-tail-all-flips.py** for the
whole-flip cases, using C++20. The optional flag
CXXFLAGS=-march=native enables native bit counting.
