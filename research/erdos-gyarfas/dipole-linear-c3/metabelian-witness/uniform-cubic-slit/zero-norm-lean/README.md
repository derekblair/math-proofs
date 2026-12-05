# A simple C32 in the zero cubic-norm single slit
Run `bash replay.sh` with Lean 4.27.0 and compiled matching Mathlib. Installations
at different paths can set PETER_MATH_TOOLCHAIN, MATHLIB_DIR or LEAN_BIN.
The actual graph theorem is OrderTwoSlit.zero_norm_c32_five_image.
The abelian fiber need not be finite. Assume T³=1, distinct identity and marked
neighbors on each row (a,b outside im(T−I)), (T−I)(b−a) nonzero, injective
doubling, and at least five distinct elements of im(T−I). Assume also that a,b
have zero cubic norms (1+T+T²)a=(1+T+T²)b=0. The conclusion
is a simple cycle of length exactly 32 using the single retained bridge.
The theorem takes explicit preimages of five distinct points; the image-count
premise is weaker than nine and applies whether a,b project to equal,
opposite, or independent classes modulo im(T−I).
The tape is 01012012012012102012102102102012. Pure collisions are ruled out
from the hypotheses. Every mixed collision either projects to a nonzero
scalar multiple of precisely one of the two nonzero shift classes, or gives
one of four explicit values of (T−I) applied to the start. Therefore at
least one of the five starts is good. Lean checks each edge, every distinctness
obligation, and the quotient and pigeonhole arguments. The branch with nonzero
cubic norm does not follow from this archive.

The companion callback-free theorem OrderTwoSlit.origin_zero_norm_c32
accepts a common cubic norm equal to (T³−I)s. Shifting by −s makes both
new cubic norms zero; the fixed cubic subfiber and five start hypotheses
are concrete, and the C32 embeds back in the original slit. Unique halving
is assumed for this companion. No cubic-cycle existence premise remains.
Pinned Mathlib revision: a3a10db0e9d66acbebf76c5e6a135066525ac900.
