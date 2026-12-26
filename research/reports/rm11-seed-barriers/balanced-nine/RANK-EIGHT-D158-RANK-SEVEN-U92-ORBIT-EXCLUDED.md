# First u92 signed short orbit is excluded

The u92 short orbit with support mask
`00000000000000010000000100034117` and negative sign at site 14 is
excluded in the 31-point, minimum-ten, rank-seven branch of the balanced
nine-variable nonlinearity-242 problem. This is the third excluded
signed short orbit, after [u107](RANK-EIGHT-D158-RANK-SEVEN-U107-ORBIT-EXCLUDED.md)
and [u104](RANK-EIGHT-D158-RANK-SEVEN-U104-ORBIT-EXCLUDED.md).
It does not exclude the other 24 orbits or solve the conjecture.
Other entries with short spectral weight 92 are distinct.

## Symmetry reduction for the middle cases

Use the coordinates, short unsigned quotient transform A, modular
targets J,J,J,J+2, and cost profiles from the
[outer projection analysis](RANK-EIGHT-D158-RANK-SEVEN-U92-OUTER-PROJECTIONS.md).
Those first exact checks exclude q=6–13 and q=19–21, where q is the
number of occupied spatial quotient fibres. Full rank excludes q<6.

For the remaining sizes, translating all four spatial channels by the
same quotient vector preserves their frequency support sizes and
defects, and changes the singleton product modulation only by an
overall sign. It also preserves the absolute value of every unsigned
quotient coefficient. Thus one may choose the anchor mask smallest
among its 32 translates.

An additional exact control enumerates affine symmetries y↦My+b of J.
The first six affinely independent points determine each map; the
control checks all their placements in J, verifies the whole set and
retains 48 distinct linear parts satisfying M(2)=2 and |A(My)|=|A(y)|.
For an inverse spatial channel f, the transformed channel
`x ↦ (-1)^(b·M^{-T}x) f(M^{-T}x)` has transform
`y ↦ Fourier(f)(My+b)`. Its spectrum still has the same defect.
The common modulation multiplies four signs at every singleton,
leaving their product unchanged, and M(2)=2 preserves the character
that distinguishes the translated target. Unsigned quotient
coefficients are only permuted in a way preserving the cap.
Rank and sizes of spatial fibres are unchanged.

Sorting the anchor by both this action and translation is therefore safe
for ruling out *necessary* quotient and sign conditions. No equivariance
of the untouched physical short half is needed: all the recorded tests
have zero singleton-compatible phases, prior to any final physical
tests. The total affine candidate action can have 1,536 elements, though
an individual orbit may be smaller. For an independent audit the last
hard q=14 and q=17 cases were checked with translation only as well.

## Exact middle closures

The generated profiles at q=14,15,16,17,18 number
222,201,131,99,95 respectively. The complete recorded join covers
746 of those profiles with zero compatible singleton signings after
601,354 exact phase tests. Each record identifies the solver used;
the underlying enumeration chooses exceptional fibre types and
locations, checks unsigned quotient inequalities, and derives one
channel's singleton signs from the other three. One version groups
candidate anchor pairs by the number of shared sites, which is
fixed by the topology; this changes only the traversal.

The two remaining q=18 profiles use smaller exact checks:

- In (17,17,16,16) with costs (1,1,5,5), the 17-site cost-one
  masks have unique phases. If those masks coincide, the two low
  channels after modulation can differ outside their common
  singleton core at at most one spatial site. This contradicts the
  disjoint-target argument from the outer analysis: zero differences
  cost at least eighteen, and one nonzero site has 32 active
  coefficients while the two spectra have total size at most 28.
  If the masks differ, the three exceptional doubles form a path
  with the higher-weight channels in the middle. The remaining
  5,376 support layouts all violate the unsigned quotient cap.
- In (18,18,15,15) with costs (3,3,3,3), the three doubles all
  belong to the two weight-18 channels. The 18-site mask extends
  the common 15-site mask by the three exceptional labels.
  The source-mask join finds 506,880 possible layouts; 18,432
  satisfy the unsigned quotient constraints. The normalized
  phase-XOR check checks 38,400 pairs with none compatible.

Run `bash replay-u92-middle.sh verify` to regenerate the low-cost
controls, symmetry set, and profiles, verify the recorded coverage
and rerun the two specialized checks. Run it in `full` mode
to recompute the recorded generic scopes too. The previous draft's
Lean lemmas verify local fibre support and the disjoint-target
defect inequality, but the orbit-level computations and the
full conjecture are not verified in Lean.
