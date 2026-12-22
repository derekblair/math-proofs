# Concrete corollaries of the completely checked general affine slit

Build the frozen cubic base and the General-Affine-Slit-Lean-Overlay
(SHA-256 b2dd0a88068f52281e57c0ed68d9bfc710c8be0783f030d907f20b9827336556).
Then run `bash replay.sh /path/to/built-cubic-base /path/to/built-general-overlay`.
Uses ordinary Lean 4.27.0 and matching Mathlib
a3a10db0e9d66acbebf76c5e6a135066525ac900. No binaries are included.

`OrderTwoSlit.General.affine_slit_dyadic_of_odd_iterate` proves the
actual simple-cycle conclusion when T has an odd positive iterate equal
to I, with injective doubling in F, proper affine marks a,b, and
(T−I)(b−a)≠0. It derives the quotient doubling premise by the sum of
the odd orbit, and derives both anti-fixed hypotheses.

`affine_slit_dyadic_of_unipotent` proves it when T−I is nilpotent,
doubling is injective in the fiber and its displacement quotient,
and the same proper/nonfixed mark assumptions hold. An optional
corollary derives the quotient premise from unique halving in F.

`integral_shear_c8_or_c32` gives a concrete infinite-order example:
F=Z², T(x,y)=(x+y,y), and any two shifts with distinct nonzero second
coordinates. It derives every premise, including no torsion on the
displacement quotient, and the conclusion is C8 or C32.
