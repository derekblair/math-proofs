# Adjacent mixed monochromatic twig pairs supply exact path generators

This certificate gives an unbounded structural exclusion on long
paths, including paths with one-overlap or other endpoints. Two
adjacent monochromatic off-arms at different labels are not
individually useful as off-arm high-variation factors. Paired
together, however, they are a literal source of one independent
pair translation with fixed linear palette. This gives new
unconditional path contact and exact pure-period criteria. It
does not settle a general common-core path.

## Exact two-fork token

Normalize each incoming/outgoing stem to Klein-four colour A.
Center each branch load by subtracting an A at any one fixed
reference label. The resulting loads take values in the
even-total group on the actual labels. Each rooted profile
is invariant under tau, the exchange of B and C. Use the
palette permutations L=(A B) and R=tau∘L=(A C B). A literal
fork can apply one of
    f ↦ L(f)+R(q),   f ↦ R(f)+L(q)
for any particular chosen attainable centered off-arm load q.
Both orientations are physical; no projection is substituted.

For two consecutive monochromatic off-arms with centered
loads u,v, consider these two affine composite maps:
    f ↦ L(L(f)+R(u))+R(v);
    f ↦ R(L(tau(f))+R(u))+L(v).
The input tau in the second map is legal because the incoming
actual A-normalized profile is tau-invariant. Both maps have
IDENTITY linear palette, since L²=I and R L tau=I.
When the twig labels are x,y, the constants differ by
A(e_x+e_y), independently of the centering reference.
Lean checks this entire one-coordinate palette calculation,
and a literal independent oracle checks every one of the
36 twig label pairs and 1024 centered possible inbound words.
We call the two adjacent vertices a token. Each switch choice
is allowed for EVERY attainable input point, preserving the
whole input profile rather than merely one chosen point.

## Rank transfer across any gaps

Select any ordered family of nonoverlapping tokens. At each
remaining intervening fork choose one actual load off the path
and one allowed orientation, fixing both for the entire
construction. The token maps always have the same linear
part, so this schedule gives an explicit affine image P(F)+c
of the entire input profile F plus all independent binary
choices of one direction at each token. Changing an earlier
choice only changes its transformed translation, never any
subsequent palette. This is a literal simultaneous lower
profile, not a claim of an exact period for a superset.

For a selected token, its final axis is the image of A under
the fixed suffix palette. Two consecutive selected tokens
have same axis if there are no intervening forks; exactly one
unselected fork forces distinct axes, with either change
available; a gap of at least two unselected forks allows
any relation between them. To see this, the compositions
of two carried maps L,R send A to all three nonzero colours,
and any further permutation preserves reachability of all
three. Choose gaps backwards, maintaining the existing suffix
palette; a gap of length one allows either axis other than
the existing image of A. The last token's axis is A if the
trailing gap is zero, either other colour if the trailing gap
is one, and arbitrary otherwise. This rule applies even when
unselected off-arms are nonmonochromatic.

For each final axis d choose its token graph of pair edges on
the marks. Its generator span U_d consists exactly of binary
words of even parity in each connected component: the pair
vectors along a spanning tree generate every difference inside
that component. Let r_d be its rank. Because C=A+B, the sum of
the three colour-axis generator subspaces has rank
    r_A+r_B+r_C - dim(U_A ∩ U_B ∩ U_C).
Indeed a relation pairs equal binary words in all three axes.
If the rank is ten, the resulting literal normalized profile
is FULL and matches any nonempty opponent. In particular, two
ordered spanning-tree token blocks separated by a fork, with
no single-fork gaps inside either block, can be made independent
axes by the gap rule. They force complete contact on six labels.
The independent oracle gives a literal 21-fork example using
only mono twigs and starting from a single arbitrary base load.

## Eight-switch contact at full-support common edges

A sharper useful criterion on a common-core path is one full
axis D (rank five via a spanning tree) plus rank three after
projecting the remaining axes to the quotient by D. This
three-dimensional quotient-direction span consists of the
two other axes' token pair edges and identifies the six marks
into three connected groups. Both starting and opposing literal
profiles have full original support, so their group projections
also have full support. This conclusion works if D is not
the opposing stem A, or if the fixed carried palette P sends
the input stem A to an axis other than D.

Take the nonzero scalar colour bit lambda vanishing on D.
Our actual lower family contains the entire fixed paletted
input profile with the full D translations and all three
binary quotient directions. The only remaining match condition
is equality of lambda after the three groups are coalesced,
up to the fixed offset c. There are four such grouped values
in one parity class. In a full-support normalized profile, the
scalar cut across each nonconstant subset of groups contains
both nonstem colours B,C. If the relevant stem survives
lambda, these give both bit values on every nonzero group cut,
so the projected affine set cannot have fewer than three of
the four points. If lambda instead kills the stem, the
nonstem values both have bit one, so the projected span
contains witnesses for every nonzero cut. Because dimension
is two, it has at least two distinct points. These simple
projection thresholds are Lean-checked in the group of
size four. At least one of the two profiles is in the
first (three-point) situation by the hypothesis on D and P.
Thus the two projection sizes sum to at least five; for
ANY translation offset there is contact. To lift the match,
fill the residual lambda difference by the actual selected
three token directions, then fill every remaining high
component by the full D-axis space. The two profiles therefore
share an exact literal load vector. This transport argument
requires the ENTIRE carried start profile. It is not valid
if one keeps only a single arbitrary chosen cube anchor.

## Exact pure periods on a confined interval

There is also a stronger exact conclusion on a proper subset S
of marks. Assume ALL off-arms of a path interval use only S and
reserve its first two forks. Suppose after them there are two
ordered token blocks spanning S in distinct final axes, as
above (or any schedule giving both complete axes on S). Center
at a reference mark in S. Every exact affine map in the interval
has its translation supported in the two even spaces on S,
and has a global palette permutation. Conversely the suffix
token construction realizes all those translations under a
fixed linear part. At each fork the exact affine-map family is
stable under left tau, because tau interchanges the two palette
rules. The two reserved arbitrary forks, using a fixed actual
point at each and the input tau symmetry, give all six linear
parts (Lean checks the finite table). The later complete
translation span absorbs all their offsets. Consequently the
exact transfer family is the ENTIRE affine group on the
allowed translation space with six palette parts. Applying it
to any true entering profile yields genuine translation
periods, not just a lower family. If |S|≥2, the original
robust six-mark noflow is impossible: merge any pair in S,
take the established ordinary robust-five flow, and restore
the leftover pair defect using its period. No cut is lowered
or projected in this step. An independent literal 11-fork
example on three confined labels gives all 96 maps exactly.

Optional density condition: in an ordered block of available
adjacent mixed-mono occurrences, suppose for every bipartition
of its used label set S there are at least 5(|S|-2)+1
occurrence edges crossing that cut. Greedily build a spanning
forest by selecting one crossing edge from a current component
cut. Each selected pair start forbids at most five starts
(itself and ±1,±3), because a distance of 1 overlaps and a
distance of 3 produces the prohibited single-fork gap. The
threshold therefore allows |S|-1 selections and ensures no
within-block single-fork gap. Two such blocks separated by a
spare fork satisfy the structural spanning criterion.

Replay: python3 independent.py and lean Tokens.lean (Lean 4.27.0).
The geometric transfer and graph rank arguments are written proofs;
Lean checks the palette, direction gap, and four-state projection
identities rather than formalizing all physical marked trees.

## Repeated monochromatic words

Let W be any literal off-arm label word of monochromatic twigs,
using s≥2 distinct labels S. A robust six-mark noflow cannot contain
2s consecutive copies of W. This does not require a minimal
counterexample or a length restriction on W; even the individual
monochromatic branch shapes may vary.

The adjacent distinct pairs within a single W connect S, since
W walks through all its labels. Fix s−1 adjacent occurrences forming
a spanning tree, and order their starting indices increasingly.
Reserve the first copy of W, which contains at least two forks.
Place the first selected pair in the second copy, the second
selected pair in the next copy, and so on. Successive starts are
at distance at least |W|+1≥4 when there are two such pairs;
when |W|=2 it is a one-pair block. Thus no pair overlaps and no
single-fork internal gap occurs. Leave one entire spare copy,
then do the same in s−1 more copies for a second spanning block.
The spare copy provides a legal axis switch (the start-distance
across it is at least |W|+2). Exactly
1+(s−1)+1+(s−1)=2s copies suffice. The full confined affine
transfer theorem applies. All pairs in S are exact periods in
the actual resulting branch, contradicting robust-five merging.

When s=6 and both boundary branch profiles are full-support,
one can also use five pairs in the first block, three in the
second, with one spare copy but no reserved prefix: nine
consecutive copies suffice for the full-support eight-switch
contact criterion, with the earlier complete axis chosen
different from the final opposing stem A. If the trailing
gap after the final token is one, choose the later axis
different from A and the earlier complete axis as either
other non-A colour; if the gap is zero, use A for the later
axis; if the gap is at least two, either choice can be made.
Thus this separate six-label assertion is purely a contact
claim, not a report of exact transfer saturation.
