# All displacement images in the zero-norm cubic slit

Lean's ordinary kernel proves a simple C8 or C32 in the actual retained
one-bridge slit when T³ = I, the fibre is an abelian group with injective
doubling, both marks have zero cubic norm, the marks are outside the image
of T−I, and b−a is not fixed by T. There is no image-cardinality assumption,
finiteness assumption, or unresolved cycle-existence callback.

The main endpoint is OrderTwoSlit.SmallCubicModels.zero_norm_any_image.
The small-image proof shows the image is either contained in
{0,j,−j} for j=(T−I)(b−a), or has at least five explicitly constructed
distinct images. In the former case T fixes j and the cubic norm reduces
to tripling; the two marks therefore generate one of six embedded
torsion models. The affine coordinate maps preserve actual edges, are
injective, and transfer the literal model cycles already checked in the
sibling zero-norm-small-image directory. In the latter case, apply the
previous ordinary-kernel C32 construction on the five chosen starts.

There is also an actual local-origin endpoint
OrderTwoSlit.SmallCubicModels.origin_zero_norm_any_image. It needs unique
halving in the ambient fibre and a common norm equal to (T³−I)s, rather
than assuming T³=I everywhere. After rebasing by −s, it works in Fix(T³);
here too no displacement-image lower bound or callback remains.

These are restrictions of the full cyclic and Erdős–Gyárfás questions.
In particular, nonzero cubic norms not removable by a common rebasing
are not covered by this package. No publication-priority claim is made.

Replay with bash replay.sh from this directory and the two sibling
zero-norm-lean and zero-norm-small-image directories present. Lean
4.27.0 and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900 are pinned.
