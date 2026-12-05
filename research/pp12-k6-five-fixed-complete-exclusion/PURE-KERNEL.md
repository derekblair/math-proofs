# The f=5 label/gauge kernel is trivial

A blockwise endpoint flip is a cut on the fifteen alignment bits.
On a two-triangle moved support it also toggles the relative phase
exactly when it flips one of the two chosen component starts, but not
both. Within a moved conjugate pair, exchanging the color names changes
neither alignment bits nor the relative phase.

A duplicate fixed matching pattern may be exchanged. Its toggle
mask is outside the moved support union, since the two copies fill
both alignments on every edge they use. Two such toggle masks are
disjoint, and each is nonempty. A repeated moved support is necessarily
a six-cycle (an identical triangle would force opposite parity).
There is at most one repeated support and it occurs exactly twice.

If the moved supports are distinct, a cut equal to a sum of duplicate
fixed toggles must vanish on their union. The union is connected:
a six-cycle itself is connected, and the union of any two distinct
partitions into complete triples is connected. For the latter
statement a disconnected union would have components formed by
whole triples from both partitions; it would therefore have exactly
two components of three vertices, forcing the partitions to agree.
Consequently the cut is constant, which is trivial modulo the common
flip. The disjoint nonempty masks imply that no nontrivial combination
of duplicate-label toggles alone is zero.

If a repeated six-cycle R occurs, the third support T cannot share
any edge with R, by the two-alignment capacity. A nontrivial putative
kernel must include the whole-support label toggle on R; if it does
not, the preceding connected-union argument applies. Matching that
toggle means the endpoint flips alternate along R, while vanishing
on every edge of T. Therefore every edge of T lies inside one of the
two alternating parity classes of R. Those classes each have three
vertices, so T is necessarily the two triangles on those classes.
The alternating cut flips exactly one whole triangle, toggling T's
relative phase. But exchanging the two R slots and any repeated
fixed colors changes no relative phase. This contradicts equality
in the full alignment-and-phase coordinates.

Thus the pure blockwise gauge/label kernel is trivial before taking
any block-permutation stabilizer. This is a statement about the
physical normal-form model, not a rooted exclusion or a plane-
existence claim.
