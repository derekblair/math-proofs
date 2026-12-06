# Mono-attachment and the proper-overlap-four single-edge obstruction

Take five visible label coordinates locally: four shared groups and one
exclusive group w. The root edge is the only path edge between the two
exclusive group spans. Each child of its root endpoint contains w
(the endpoint of the exclusive group's minimal connecting subtree).
Let F_w be the row set of balance-zero at w, projected onto four shared
labels. At a global noflow, both slices must be disjoint. If both
are rich, both are vertical-only: complete rows are horizontal in
the normalized (p,v) slice convention and meet a vertical column;
two complete rows meet via the tau-diagonal. Full profile is never
an obstruction. Discard any reachable half with a pure shared
pair translation period by the five-mark merge theorem.

The two children necessarily have proper normalized five-mark
profiles when considering a vertical-only slice. If both rich,
their fork is full, ruled out. Suppose one is rich. Its V column
parameter is p (constant), its H row parameter is v (constant);
the odd indicator v, not v+t, encodes the A-part of the actual
load. The fork recurrence on odd v is still
(p',v')=(v+q+b,p+b), union its tau image. The two parameter
projections of the other child are called q,b.

A V-only raw child combined with the other gives a complete
horizontal row in the slice whenever p_w=b_w somewhere. To
avoid this, all p_w of V columns are the same, the other child's
bit b_w is constant and opposite, and therefore its q_w is zero:
tau sends b to b+q. Since w occurs in the other child, constant
b_w and q_w=0 mean it is monochromatic w. Indeed the exact
affine hull of any non-mono support includes all pure vertical
differences e_i+e_j over that support, so b_w cannot be constant.
A V-only raw child is a first rich birth (a rich predecessor always
gives inherited H).

Suppose instead one child has an H row. For every horizontal
anchor h and other point (q,b), the tau-diagonal of the H row
gives a horizontal row in the w=0 slice when h_w=q_w. To prevent
this, all h_w are one common bit, and q_w is the constant
opposite bit. If q_w=0 then, as the H row case gives a vertical
column at w when h_w+q_w+b_w=0, and v' can be chosen freely,
mono and non-mono twins separate as follows: h_w must be 1, and the other child is
monochromatic w. In detail, the exact horizontal direction space
of a profile is E_L+E_R for its own child supports L,R. If w
occurs with another label in either child, that direction space
contains a vector changing q_w, contrary to q_w constant. If w
occurs only in monochromatic children, then either both children
are monochromatic w, or just one is and its sibling has no w.
In the latter case the two disjoint child supports force q_w=1
directly from the fork recurrence, contrary to q_w=0. A supplied
leaf is included in the monochromatic case. Moreover any V
column of the rich child must have p_w=0; otherwise combining
with monochromatic w of load A gives a horizontal row at w=0.
If q_w=1, the affine hull horizontal direction
space forces w to occupy a whole monochromatic child of the
other root, with w absent in its other child. Thus its scalar
loads at w are exactly B,C, and h_w=0. The rich child cannot
have any V column, because b_w takes both values. It must
be H-only with anchors all zero at w.

A raw H-only profile with all row anchors constant at w is
either a birth, or its predecessor was a V-only birth, with a twig
whose v_w is constant (otherwise inherited rows hit both values).
Such a twig is absent at w or mono w. If a predecessor supplies
an H row, the fold also supplies a V at the parent, incompatible
with H-only. The candidate raw H with h_w=1, V columns allowed
only at p_w=0, has a similar recursion: if H is inherited from
an H predecessor, inherited V columns force the old H anchor
and the twig v_w constant equal; the twig has q_w=0; inherited H
rows then require old h_w=1 and twig mono w. Any predecessor
V column must likewise have p_w=0. The only suffix of arbitrary
length is thus mono w attachments.

For mono w attachment, with odd v and d=e_w (or even convention
d=e_w+t), define U(p,v)=(v+d,p+d) and tau(p,v)=(p,v+p).
Then T(F)=U(F) union tau U(F). Because F is tau-stable, U^2=1
and (U tau)^3=1 give T²(F)=F union U(F) union tau U(F) already
T-stable. For normalized complementary cut costs at w-included
mask, mono attachment updates (a,b) -> (min(4,a+1,1+b),b);
a,b differ at most one. Within two updates it stabilizes; a
w-excluded mask reverses the coordinates. Each nondominated
upper pair can be pushed independently through this monotone map.

This is an exact local reduction only when all shape cases are
covered. It is not an argument for an arbitrary six-mark center.

## Completed corrected V/V terminal census

In the packed four-visible flag, index 8*p+v fixes p and varies v
over the low consecutive byte for a V column. H instead fixes
v and varies p across eight bytes. The checked implementation uses
separate named types and selects V-only explicitly. The independent
Python check asserts V existence and H absence on every output row;
ordinary Lean finite controls verify both axis signatures.

The completed run considers 586139617 raw products, 577662220 after
the eligibility gates and 144269 projected candidates before profile
type filtering. There are 122 V-only endpoint orbits from the raw
horizontal families, 125 including V-only births paired with
monochromatic w, and 160 after all thin-thin origins. These 160
canonical V-only possible endpoints have no disjoint pair under
any relative label permutation, even without final cut testing.
Independent literal replay checks all 309120 comparisons.

This finishes the one-edge both-rich case. Combine with the separately
frozen proper-four thin-endpoint packet and the inherited-H path
argument for connectors of length at least two: every proper cut with
four shared labels is now covered. Proper cuts with fewer shared
labels are the earlier separate results. Consequently any robust
six-mark obstruction would have all six marked Steiner subtrees
pairwise intersecting, hence sharing a common vertex by the Helly
property of subtrees of a tree. No full six-mark theorem follows.
