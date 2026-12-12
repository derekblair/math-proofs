# The cubic affine single-slit theorem, with no image restriction
Run `bash replay.sh` on Lean 4.27.0 with compiled Mathlib
a3a10db0e9d66acbebf76c5e6a135066525ac900. The script checks the
source manifest, re-emits the literal trace proofs and compares the bytes,
then invokes the ordinary Lean kernel on all local sources.

Let F be any uniquely 2-divisible abelian group, T an additive automorphism
with T³=I, and a,b two shifts outside J=im(T−I), such that T(b−a)≠b−a.
The theorem `OrderTwoSlit.cubic_dyadic_any_image` gives a simple cycle of
length 4, 8, 16, or 32 in the actual single-retained-bridge slit graph.
No finiteness, norm, image-size, or affine-cycle callback remains.

`OrderTwoSlit.origin_dyadic_any_image` has no requirement T³=I globally:
it assumes T³(b−a)=b−a and (T³−I)a=(T−I)(T³−I)s for a given s, then proves
a simple cycle of the same allowed lengths in the original slit. Its proof
translates the origin by −s and embeds the fixed cubic subfiber into the
actual graph, with the cubic case solved by the preceding theorem.

The kernel proof splits into zero norm, five displacement starts, and the
three-value displacement case. Zero norm and the image classifier are
provided by CubicZeroAnyImage and its exact finite chart source closure.
In the mixed-norm three-value case the projected shifts may be opposite.
If so, the two-times projection exit gives C8, or the three literal
coordinate traces for b=−a+h(T−I)a give C16; if not opposite and no
two-times relation holds, at most one mixed collision target is eligible.
Each graph compiler checks actual walk adjacency and full vertex
distinctness. The result is scoped to this affine slit and is not a
solution of the unrestricted Erdős–Gyárfás conjecture.
