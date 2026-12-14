# The cubic affine slit with injective doubling only

This overlay strengthens both endpoints in the accompanying
`Cubic-Slit-Full-Lean.tar.gz` base. Build that base first and pass its checked
source directory to `bash replay.sh /path/to/base`. Lean 4.27.0 and the same
compiled Mathlib revision are required. The overlay uses ordinary kernel
checking and contains no compiled binaries.

The checked endpoints are
`OrderTwoSlit.NoTwoTorsion.cubic_dyadic_any_image` and
`OrderTwoSlit.NoTwoTorsion.origin_dyadic_any_image`. They replace
bijective doubling with injective doubling, and change no other premise
or cycle conclusion. Thus the fiber can be a torsion-free additive lattice
that is not divisible by two. No finite-image or norm assumption is
introduced.

The key lemma `OrderTwoSlit.cubic_quotient_difference_no_two` shows that
J=(T−I)F is 2-saturated under T³=I: from 2x∈J, the cubic norm gives 2Norm(x)=0
and hence Norm(x)=0. Then (T−I)(Tx+2x)=−3x, so 3x∈J too, hence x∈J.
This verifies the only quotient step that had previously used halving.

The exact boundary control is documented in ONE-BRIDGE-CONTROL.md; the replay also runs its independent exhaustive Python check.
