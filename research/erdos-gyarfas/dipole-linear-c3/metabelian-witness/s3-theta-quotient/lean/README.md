# Generating-mark S3 quotient theta, Lean 4.27

Actual model: vertices Bool × Equiv.Perm (Fin 3), with marked
multiplication by 1,s,t forward and inverse backward.
`S3Theta.theta_of_generating_marks` proves a genuine theta of three
simple internally disjoint length-four routes for any s,t generating
S3, without assuming the marks are transpositions. The literal route
and endpoint table are checked for every distinct transposition pair by
kernel decision; generating marks are proved noncommuting and an exact
finite rebase table finds an allowed transposition gauge. The
rebase/swap maps are proved injective and preserve actual adjacency in
the original marked graph. The shape has Nodup across both endpoints
and all nine interiors.

`S3Theta.common_endpoint_lifts` uses the shared route/simplicity
compiler ThetaSubstitution: two length-four actual lifts of disjoint
projected arms that land at the same actual terminal vertex form a
simple C8. It assumes the actual path-lift routes and collision
hypothesis. `S3Theta.generating_C8` supplies the corresponding actual
base cycle as a corollary. Neither endpoint constructs a kernel
group chart or handles the three distinct relative shifts; the full
metabelian quotient theorem is not end-to-end Lean here.

Run LEAN=/path/to/lean MATHLIB=/path/to/built/mathlib4 sh replay.sh.
Lean 4.27 with matching built Mathlib, standard kernel axioms,
no native oracle or sorry.
