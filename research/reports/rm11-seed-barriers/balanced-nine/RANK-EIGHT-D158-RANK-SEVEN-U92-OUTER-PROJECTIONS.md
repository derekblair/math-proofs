# First u92 orbit: only 14–18 occupied spatial fibres remain

This is a partial exclusion in the balanced nine-variable
nonlinearity-242 problem, within the 31-point, minimum-ten, rank-seven
branch. This u92 is the signed short catalogue entry with unsigned mask
`00000000000000010000000100034117` and its sole negative sign at 14.
Other entries have the same spectral weight and are not addressed here.

## Coordinates and costs

With spatial basis (6,10,1,2,16,32,64), use the first two directions as L.
The four projected targets on F2^5 are three copies of
J={3,6,7,8,16,25,26,28,29} and one J+2. This is checked directly from
the original short's signed Walsh sums modulo 3 in
`u92-coordinate-control.py`. The unsigned short quotient locations have
multiplicities given by the list (0,1,2,2,2,2,4,5,8,16).
Modulation by character 2 removes the target shift, and the singleton
parity then differs by that character. Because J has nine points,
each channel's cost d and inverse weight w obey d≡2w (mod 3).
The joint cost cap is twelve. As before, a rank-seven opposite cell
requires a rank-five quotient, hence at least six occupied fibres.

For q=6–13, there are 299 exact cost profiles. Full enumeration of
exceptional fibre labels, three signed-spectrum families, and the
derived fourth signing gives no compatible layout. The complete
recorded output for these sizes is split across two logs.

## Sparse spectral difference bound

Consider two spatial signings after undoing the modulation in their
comparison. Their Fourier targets are J and J+2, which are disjoint.
If H is the support of the difference of their spectra, then outside H
the spectra agree, and inside H at least one is nonzero. Pointwise
minimization of the two defects gives a lower bound of
`|H symmetric_difference (J union (J+2))|`. The pointwise and summed
inequalities are kernel-verified in `RankSevenU92DefectPair.lean`.

When the spatial difference is a single nonzero point, H has size 32.
If the combined cost is at most twelve, the two frequency supports have
total size at most 9+9+12=30, so their union cannot cover H.
If the difference is zero, the lower bound is eighteen, again impossible.
For two nonzero point differences, H is an affine hyperplane; if the
combined cost is at most ten, its intersection with the target union
has at least twelve elements. The exact hyperplane control leaves
only four possible difference directions: 24,25,28,29.

## Three largest projection sizes

- At q=21 all four inverse masks coincide. Any clean channel supplies
  one of 192 possible weight-21 inverse supports; all violate an
  unsigned quotient bound. Otherwise the budget forces defects
  (3,3,3,3); the full recorded join made 1,932,896 phase tests with
  no compatible signing.
- At q=20 the two weight-20 masks coincide and the two weight-19
  masks are their common core. Six of the eight cost profiles are
  excluded by the generic join. In (1,1,5,5) each weight-20 cost-one
  mask has exactly one phase modulo overall sign, so the two core
  channels of cost five would agree after modulation, violating the
  defect bound eighteen. In (4,4,2,2), equal core phases would make
  the two high channels' difference after modulation supported on at
  most the one exceptional point, which is impossible by the preceding
  argument. Distinct core phases lead to 4,992 eligible layouts and
  15,744 high-channel phase-pair trials, all excluded.
- At q=19 all 51 cost profiles are exhausted. The generic recorded
  join covers 49 of them. For four weight-18 masks at cost three,
  each pair has the same mask and the two masks differ at two
  locations. The exact pair-XOR check covers 1,041,216 support layouts,
  of which 123,840 pass the unsigned quotient test, and 276,960 phase
  pairs with no match. The other missing profile has inverse sizes
  (19,19,17,17), costs (5,5,1,1). The weight-17 cost-one phases are
  unique, reducing the two high channels to the hyperplane bound.
  The four allowed directions give 7,296 unsigned layouts and
  27,648 phase trials, none compatible.

Run `bash replay-u92-frontier.sh` to recompute the sectors stated here;
`u92-recorded-special-scopes.log` records the specialized checks.
Several expensive generic runs use a delayed third dictionary. The
Lean component is a local algebraic lemma, not a verification of the
profile generation, entire u92 orbit, or original conjecture. Sizes
14–18 remain open for this orbit.
