# The anisotropic rank-four case cannot have half-distance 144

The rank-four, weight-160 profile of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897)
now allows only half-distances **146 or 148**. In particular the
twenty-four-defect branch is fully excluded. This is exact
computer-assisted mathematics, not Lean verification. The
rank-four case and general problem are not decided.

By the [previous distance census](RANK-FOUR-COSET-CENSUS.md) and
the later [fourteen-defect exclusion](RANK-FOUR-FOURTEEN-DEFECT-EXCLUSION.md),
the possibilities at distance 144 are (t,m)=(0,24),(2,20),(4,16).
The compatible w values are 0, 1, and 0 or 2 respectively.
Thus the spatial zero-radical fiber of u has weight either
zero or four. In all cases u has total support 112 and
h0+2h2=8, where h0 counts zeros in U's singular sectors
and h2 counts magnitude-four entries in its active sectors.

## Every spatial fiber has even occupancy

In any of the six singular active sectors write U(a,b)=8s(b),
with s in {0,±1}, and let Z_a be the zero set of s.
Then its four-variable spatial inverse J_a(z) is H4(s)(z)/2.
Subtracting its value at zero and reducing modulo two gives
```
J_a(z) - J_a(0) = z dot (XOR of Z_a)  (mod 2).
```
Indeed the difference is minus the signed sum over b with
z dot b=1, and the full hyperplane has even size. Parity of
J_a(z) equals the occupancy parity of u in that fiber,
independently of a, and the zero-radical occupancy is even.
If this shared linear form were nonzero, every Z_a would be
nonempty. Its cardinality is even because H4(s)(0) is even.
Six nonempty even sets would require h0>=12, a contradiction.

The singular-union zero lower bound gives h0>=4, hence h2<=2.
There are four possible patterns of the active low coefficients.

## All active sectors flat

The local ternary bank for ten flat active sectors never
has a weight-four fiber, so the zero-radical fiber is empty.
The [all-flat exclusion](RANK-FOUR-TWENTY-FOUR-FLAT-EXCLUSION.md)
depends only on the half-sum data: empty distinguished fiber,
support 112, h0=8, flat active sectors and the U Walsh values.
Thus it applies to all the distance-144 profiles here,
regardless of the defect count in the half-difference.

## One singleton or one double sector

A sector with exactly one low coefficient can be modulated
to put it at frequency zero with value -4. Its inverse J is
constant -1 modulo three, even, with sum -4 and squared
energy 136. Start with sixteen values +2: sum 32 and energy 64.
The only possible changes inside the remaining energy are to
-4 or +8, changing the sum by -6 or +6 and the energy by 12
or 60. The two exact totals force six -4 and ten +2 entries.
In particular every magnitude is two or four, in any
normalization. When this is the only singleton sector, a local
ternary census proves for each fiber
```
18*occupancy - flat_active_energy - 72 >= 0.
```
The required sum is -432, impossible.

For one double sector, normalize the two low values to +4
at 0 and -4 at p by radical frequency and spatial shifts and
a common sign. The inverse has residue zero on p dot z=0
and -1 on p dot z=1. Its sum on the latter eight fibers
is 4. The same local census, now allowing both residues,
proves
```
-5*(flat_active_energy + Jstar^2) + 72*occupancy
    -16*[p dot z=1]*Jstar -128*[p dot z=1] >= 0.
```
The required sum is -144. This applies even if the spatial
shift moves the distinguished fiber; the inequality does not
use its position.

## Two singleton sectors

Both projections have only magnitudes two and four by the
single-defect argument. The zero-radical fiber cannot be empty
since each singleton projection is nonzero modulo three there;
hence its weight is four. After frequency normalization the
relative ternary phase of the two columns is either constant
+1 or -1, or an affine sign character taking its initial sign
on eight fibers and its opposite on eight. We consider both
initial signs and both phase cases, allowing either common local
sign as a conservative relaxation.

For every pair of active directions and every candidate weight-four
row in the distinguished fiber, enumerate all local integer rows.
Scale squared energies by 36 in the ordinary active columns,
and by 4 elsewhere. The required sums are 4 for each ordinary
active column, 34 for the two singleton columns, 12 in the
zero-active singular column, and 16 in the other five. The
zero-active value uses h0=4: if its zero count were two, each
singular union would force two more in its other coset, which is
impossible. Subtract the distinguished row and count the 15
remaining fibers and 0 or 8 opposite phases.

The replay verifies 180 modular separators: each is an integer
linear functional divisible by its modulus (12 or 24) on
**every allowed local row**, but not on the required remaining
total. Such a residue cannot occur as a sum of local rows.
The verifier does not use a solver or assume any particular
choice of normal form for finding the separators.

Replay: run `python3 rank-four-distance144-exclusion.py`,
using the adjacent certificate bank and local screen.
The earlier two flat-sector placement replays cover the
remaining all-flat branch.
