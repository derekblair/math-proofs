# A sharp local degree-one pendant profile

In the literal normalization, remove the single selected rare tag
from the selected hull of the nine ordinary K5-minus-one controls.
Its pendant word, leading to the original rare cherry, can be
treated as part of a single exterior rooted branch of the
ordinary hull. Every degree-two position along that branch has a
monochromatic offshoot, marked either rare (1) or ordinary (0).
No assumption is needed about the length of this pendant word.

At a fixed incoming stem A, let B and C be the other two
nonzero hues. The exact rare load menu of the branch is:

* Empty word: {B,C}.
* Nonempty ordinary-only word: {A,B,C}.
* Nonempty rare-only word: {0,B,C}.
* Any word with both bits: all four hues.

Normalize A=1. A new fork chooses the old branch stem h in
{2,3}; the offshoot hue is 1 XOR h. Apply the palette carrying
the previous normalized stem to h to its whole load menu,
then add the offshoot hue if and only if it is rare. Take the
union over h. The four-state exact transition graph in
RarePendant.lean shows the claims by induction at arbitrary
length, not by checking only short samples. Interchanging
the two nonstem labels of any state leaves its menu unchanged,
so the chosen palette representatives are valid.

If the pendant contains both bits, its full menu fixes any
desired rare load without changing its incoming stem. Choose
an ordinary full-rank assignment first; that complete local
menu fixes the rare entry, and ordinary switches finish.
This covers both degree-one signature types in the normalized
literal setting with such a pendant. It does not exclude rare
zero in the other normalized geometries, and it is not a
statement that cut conditions alone force a mixed pendant.
