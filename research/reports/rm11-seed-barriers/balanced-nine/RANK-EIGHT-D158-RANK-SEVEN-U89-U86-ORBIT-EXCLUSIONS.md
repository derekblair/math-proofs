# The selected u89 and u86 signed short orbits are excluded

Two additional catalogue rows cannot occur in the 31-point,
minimum-ten, rank-seven branch of the balanced nine-variable
nonlinearity-242 problem:

- **u89, zero-based row 4**, unsigned short mask
  `00000000000000010000000100010357`, negative signs at 6 and 9.
- **u86, zero-based row 23**, unsigned short mask
  `00000000000000038000000100010117`, a negative sign at 65.

These are distinct from other rows with the same spectral weights.
Together with the previous six exclusions, eight of 27 rank-seven
short orbits have been ruled out in this branch. The other orbits
and the conjecture remain open.

## General four-channel reduction

The signed short cell determines the four projected frequency targets:
restrict the zeros of its ternary Walsh spectrum to the four
characters on the selected two-dimensional subspace L. Choose a
canonical translation of each target. If the corresponding shifts
are s_j, multiplying the j-th projected sign function by character
s_j lets it be compared to the unshifted canonical target.
On a singleton fibre the four signs have product 1 before that
change, so the normalized sign constraint is character
omega = s₀+s₁+s₂+s₃. Equal canonical targets give interchangeable
channels for profile generation and the necessary singleton constraint;
the actual four shifts are restored when checking physical supports.

The Walsh support congruence and local four-channel size and sign
facts are in the [earlier Lean-checked files](RANK-EIGHT-D158-RANK-SEVEN-U98-ORBIT-EXCLUDED.md).
The profile generator applies the congruence separately for each
target cardinality. It sorts the omitted channels within each class
of equal canonical targets, without identifying distinct classes.
The nonzero inverse weights at defects 0 through 4 are enumerated;
larger defects are conservatively admitted by congruence only.

For a linear change M of quotient frequency coordinates, allow
a separate shift b_j of each target. Require the change
y↦My+b_j to preserve the j-th canonical target and require
the necessary unsigned cutoff to satisfy |A(My)|=|A(y)|.
Also require the sum of the b_j to be omega+M(omega), so the
product of the transformed signs has the correct singleton
character. These conditions yield 36 compatible linear actions
for u89 and 24 for u86. Combined with spatial translations, they
let a canonical anchor mask stand for all equivalent candidates
in the projected tests.

## Exact verification and the one full-space check

For u89, choose the spatial basis (1,8,2,4,16,32,64).
The targets have cardinalities (9,9,9,12).
The recorded search checks all 3,530 cost profiles
and tries 14,105 final phases. None meets the singleton constraint.

For u86, use the basis (6,10,1,2,16,32,64). The target sizes
are (12,10,10,10). All 4,141 cost profiles are covered,
with 64,117 final-phase trials in the projected search.
Exactly one profile, q=19, weights (18,19,19,19),
defects (9,1,1,1), has a compatible singleton phase.
The affine actions above need not preserve the unsigned
constraint at every *physical* frequency. Therefore the full test
is repeated for this profile using translations only, which
preserve every absolute unsigned Walsh coefficient.
That replay tries 882 phases, finds two compatible projected
signings, lifts all eligible channel permutations and local
phases, and finds zero passing the full unsigned inequalities.

Run `bash replay-rank7-generic-4-23.sh verify` to regenerate the
targets, symmetry controls and cost profiles, validate every
recorded profile key, and repeat the full-space final check.
Full mode also runs every generic orbit-reduced scope afresh.
The anchor symmetry, joins and full-space enumeration are external
exact calculations with written reductions, not end-to-end Lean.
