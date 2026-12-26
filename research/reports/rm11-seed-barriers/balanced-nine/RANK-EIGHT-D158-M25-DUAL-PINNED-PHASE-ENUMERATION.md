# Restricting the phase census by enumerating the dual first

For the fixed-active branch of the balanced nine-variable search, let
`S` be the sign row of a bent quadratic on six bits and let `H` be the
unnormalized Walsh transform. Then `D=H(S)/8` is the sign row of
another bent quadratic, and `S=H(D)/8`. For a nondegenerate quadratic,
completing the square shows this directly: a frequency translates the
quadratic by the unique vector paired with it by the polar form. The
normalized Walsh sign is consequently a quadratic in that frequency.
The double transform is 64 times the input, so this correspondence is
invertible.

The active spatial sign requirements pin values of `D` directly. Its
22 polynomial coefficients satisfy one binary linear evaluation equation
per pin. Rather than enumerate all `2^22` quadratics, solve these equations
first, and enumerate at most `2^(22-r)` assignments for evaluation
rank `r`. Reject non-bent duals, reconstruct the primal sign row by its
Walsh transform, and then apply the existing scalar menu and exact moment
screens. Keep the same smallest primal orbit representative to allow
a bytewise comparison.

On the [five four-active controls](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-FOUR-ACTIVE-Z127.md),
the pin rank is four. The new census visits 262,144 dual polynomials
per control and produces exactly the same phase files as the original
4,194,304-pattern coverage. This is a bound on the input space before
the Walsh and orbit checks, not a general runtime claim. No new
exclusion is claimed from this optimization alone.

Base64-decode [the source and replay archive](m25-r7-k17-dual-phase-part-00).
Gzip SHA-256: `411c39061f28a156224bb8b524b3dbc4755cef475da00e2015516713839e66c7`.
Run `bash replay.sh` after extraction. The five live bytewise
comparisons passed.
