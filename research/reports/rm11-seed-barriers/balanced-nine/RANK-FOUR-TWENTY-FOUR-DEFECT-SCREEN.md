# Local spectral restrictions for twenty-four rank-four defects

In the anisotropic rank-four, weight-160 case of Lou–Xu–Wang Open
Problem 1, m=24 forces t=0 and half-distance 144. The following
exact local analysis leaves two cases with very restricted geometry.
It is not an exclusion, witness, or Lean verification.

Write J_a(z)=H4(u on fiber z)(a), with a the active frequency,
and z in the four-variable spatial radical quotient. The Walsh
transform in z is the sector U(a,·). As t=0, the fiber z=0 of u
is empty. If k_a counts magnitude-four U in an active sector,
its number of ternary spectral defects is exactly k_a. A sector
cannot have k_a=1, because a single ternary character is nonzero
at the empty fiber. The identity h0+2 sum k_a=8 with h0>=4
leaves either ten flat sectors k_a=0, or one exceptional sector
k_a=2 and nine flat sectors.

## Ten flat active sectors

In every spatial fiber the ternary spectrum of u on the active
four-space is confined to the six singular frequencies. The
729 assignments give the following exact pairs (occupied points,
total squared energy over active frequencies):
```
(0,0), (6,0), (8,0), (10,144), (11,90), (12,144), (15,90), (16,0).
```
Total energy 1440 and occupancy 112 force ten fibers with energy
144 and none with energy 90. An energy-144 fiber of weight 10 has
four active magnitudes 6; one of weight 12 has one magnitude 12.
In an active column the energy is 144 and its nonzeros must
therefore either be one magnitude 12 or four magnitude 6. The
weight balance leaves 0, 2, 3 or 6 fibers of the latter weight-12
type (with respective spare fibers of weights {6,6}, {8}, {6},
or none).

Enumerate multisets of allowed four-frequency row supports,
covering each non-singleton column four times. Then convolve
the six-dimensional singular energy sets, after division by
four. In a singular coset its energy is 64-4z_a, where z_a is its
number of zero U coefficients. Each z_a is even as the mean is
zero. The total zero count is 8, and at least four are in the
zero-active coset: otherwise this coset would have only two and
each of its five fully singular unions would force at least two
more in the other coset. Thus the scaled energy in that sector
is at most 12, with total scaled energy 88. These integer tests
leave six supports at n12=0 and five at n12=6. None at n12=2
or 3 survives. Placement and signed consistency remain unchecked.

## One exceptional active sector

In every V coset, the mean of Y is -4 because t=0. Its number of
low entries cannot be zero (the 16 entries would be only -14 and
10), so at least eight cosets have exactly one low entry. In such
a coset the unique histogram is nine entries -14, one entry 2,
and six entries 10. Let d index the low point and S the six points
of magnitude 10. At z≠0 the projection of v is
```
sigma(a) [(-1)^(d·z) + (3/2) sum_{b in S} (-1)^(b·z)] .
```
Its parity is z·(XOR of S), and this holds also at z=0 since
the mean -4 is even. Thus the spatial occupancy parity of v,
and equally of its complement u, is a linear function ell(z).

By radical-frequency modulation and a common sign, normalize
the two low U coefficients in the exceptional sector to +4 at
0 and -4 at p. Its ternary spatial projection is 0 on p·z=0
and -1 on p·z=1. Its integer summation on these halves is 0
and 4 respectively. On the zero half its eight-point Walsh
transform is 0 at zero and 0 or ±12 elsewhere (half the sum of
two full-sector coefficients of magnitude 12), so its squared
energy there is 18r for 0<=r<=7. The whole sector has energy
128. Here h0=4, so all four zeros must be in the zero-active
coset by the same singular-union argument, and that sector
has energy 48.

The checker enumerates possible ternary fibers with the
exceptional residue fixed. For every exceptional a and
every r it verifies small integer separating inequalities for
ell identically zero and for ell independent of p. They are
nonnegative on every allowed local fiber but negative on the
required aggregate energies, weights and index counts. Thus
ell=p is forced. In the zero half the exceptional projection
is now divisible by six, with magnitude below twelve because
its energy is at most 126. Its signed sum is zero, so the
number of magnitude-six entries is even; hence r=0 or 4.
In the other half its eight entries are odd, congruent to -1
modulo three, and have sum 4 and energy 128-18r. The exact
possibilities are as follows:
 
| r | Exceptional projection on p·z=1 |
|---:|---|
| 0 | one -7, four -1, three +5 |
| 4 | six -1, two +5 |

The sole other integer sum/energy pattern for r=0 would need
a +11 entry, which the local ternary-fiber table excludes.
These statements hold for all ten choices of the exceptional
active frequency. The two cases need spatial/sign coupling
with the remaining V projections.

Replay: `python3 rank-four-twenty-four-defect-screen.py`.
It uses only integer enumeration and fixed certificates,
not a numerical solver.
