# Parity and flat-sector restrictions at distances 146 and 148

For the anisotropic rank-four profile of Lou–Xu–Wang Open
Problem 1, this note excludes all-flat active spectra at the
two [remaining distances](RANK-FOUR-DISTANCE144-EXCLUSION.md)
and proves all spatial fiber occupancies even at distance
148. Neither distance is completely excluded. The replays
are exact, not Lean-verified or independently reviewed.

## All-flat exclusion

Let J_a be the spatial projection of the half-sum onto active
character a. As before its parity equals the spatial fiber
occupancy; in a singular sector it is the linear form given
by the XOR of its zero set, because the distinguished fiber
has even occupancy. If every active sector is flat and this
linear form is nonzero, eight odd fibers must each have
active energy 90, by the exact [local table](RANK-FOUR-TWENTY-FOUR-DEFECT-SCREEN.md).
Total energy 1440 then forces five even fibers of energy 144,
so support is at least 8*11+5*10=138, impossible.

In the even case, ten fibers have energy 144, of occupancy
10 or 12, and the rest contribute zero active energy.
The distinguished fiber is empty because the local table
does not admit occupancy two. At distance 146 the total
support is 110. The energy and weight enumeration leaves
30 possible covers, each with eight weight-ten, two
weight-twelve and one weight-six fiber. Use the same
[XOR equations and quotient-kernel enumeration](RANK-FOUR-TWENTY-FOUR-FLAT-EXCLUSION.md)
to place the eight weight-ten fibers. The remaining three
are placed at distinct nonzero positions before checking
every singular column independently. There are 300
weight-ten placements and 63,000 combined placement/support
choices, none passing the exact individual sign spectra.

At distance 148, the surviving restriction has t=0 and m=16.
Every V coset has mean Y=-4, so each contains at least one
low value. Thus all 16 cosets have their unique singleton
histogram: nine -14, one 2, six 10. In any such coset, at a
nonzero spatial fiber z the projection is, up to sigma,
chi_d(z)+(3/2)H4(1_S)(z), where d is the low index and S is
the six 10-indices. The XOR of S is the common occupancy
parity slope. If it is zero, S has affine rank four: a
six-set in an affine three-space cannot have XOR zero since
its two missing points have nonzero XOR. Thus H4(1_S)(z)
is ±2 for z nonzero (its intersections with each affine
half are even, and none has size zero or six). Consequently
all the 16 V projections in every fiber have absolute
values two or four, including z=0. Parseval and even
occupancy for v force its fiber weight to be 4, 10 or 16,
so u has weight 12, 6 or 0. Ten all-flat energy-144 fibers
would all have weight 12, already exceeding 108.

## Nonconstant parity at distance 148

If the parity slope ell is nonzero, every singular coset
has at least two zeros, so h0>=12 and h2<=6. Since u at z=0
is empty, an active sector cannot have just one low entry.
At most three active sectors are exceptional. For ell(z)=1,
each singleton V coset gives projection magnitudes in
{1,5,7}; Parseval and odd occupancy restrict u's weight to
3, 9 or 15. Weight 3 is impossible: the transform of
three signed positions has only four frequencies divisible
by three, but at least seven are required to be flat active
sectors. For even z, the V projections have magnitude at
least two, so u's weight is at most 12.

Enumerate the possible ternary u fibers with at most three
exceptional active sectors, up to the 120 linear symmetries
of the elliptic quadratic. Integer energy separators leave
only exceptional directions (3,4,9), two low entries in each,
and two zeros in every singular sector. In each exceptional
sector the low pair gives a ternary inverse nonzero exactly
on one linear half-space p_i(z)=1. The joint map
(ell,p_1,p_2,p_3) has one of 26 possible image spaces,
with equal multiplicity per image point, except that the
empty distinguished fiber is omitted.

The replay rejects 22 spaces by joint-phase energy
separators. For the other four it checks absolute
magnitudes of the exceptional projections on their
parity/phase cells. In an exceptional sector normalize the
low pair to +4 at 0 and -4 at p_i. A radical frequency
shift and sign preserve magnitudes, parity and zero at
the distinguished fiber. The checker enumerates all
2^14 choices of the other signs and keeps only integer
inverses with required parity, amplitude and zero at 0.
This gives three magnitude distributions when ell=p_i,
or six when they are independent. For the all-equal
image, the three profiles also follow from the half-energy
calculation of the twenty-four-defect screen; its geometric
+11 exclusion is not used. The necessary combined profiles
in all four spaces are incompatible with the exact local
fibers. The certificate file contains 32 integer
inequalities. Their nonnegative action on every row and
negative action on each of 658 required totals are
verified directly, without an optimization solver.

Replay: run `python3 rank-four-distance146-flat-exclusion.py`
and `python3 rank-four-distance148-odd.py` in this directory.
