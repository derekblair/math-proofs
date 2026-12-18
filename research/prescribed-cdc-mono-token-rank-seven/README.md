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

## Seven-switch gate for one-overlap endpoints

Suppose there are only two independent quotient directions
after one entire colour axis D has been filled (rank 5).
This is rank 7 in the full palette space. There are FOUR
coalesced groups. Require that BOTH boundary stem colours
survive the projected bit lambda vanishing on D: equivalently
D differs from at least the actual opposing stem A and the
fixed transported input stem P(A). A single unused leading
fork, chosen independently of the token suffix, always lets
one ensure P(A) differs from D: its L and R carry A into
two different colours. If desired set D different from the
opposing A through a legal axis schedule.

The earlier exact four-mark ordinary catalogue can be checked
in this quotient. Its only three-bit normalized low projection
of cardinality four consists of the four physical odd bit
words of Hamming weight three. Its paired cap has cost 1 to
isolate any one group with the outside off that mark (and
cost 2 with the outside pin on that mark). Thus all four
groups are clean singleton clades in this one exceptional
type. The full-profile state excluded by the catalogue
generator has all eight low values and is not an exception.
The published catalogue is capped at 4 but cut-one is genuine.
Our Python checker redecodes the complete 2,871-label-orbit
exact cut/profile table, including every full-four state,
and checks these statements. Permuting groups or changing
the implicit stored parity coordinate cannot affect them.
A paired cost (1,1) on one of the two-plus-two splits also
holds in the exceptional type: after contracting its four
clean clades, its physical grouped tree is the balanced
rooted 2+2 tree.

The exact lambda sets have cardinality at least four on both
sides, because both stems survive and each nonconstant scalar
group cut takes both bit values. More precisely each lambda
is the minor low projection or its tau-conjugate, with the
same values by palette symmetry, up to the fixed offset.
If either actual coalesced boundary branch has a split
singleton group, it cannot be the exceptional type. It has
at least five projected values, and 5+4>8 ensures equality
of the quotient classes. Lift using the two literal
quotient directions and the already filled D directions.
In particular, if either endpoint has a label shared by
both its proper exterior children, the coalesced group
containing that shared label cannot be an exclusive rooted
clade. Thus the rank-7 theorem applies directly to longer
one-overlap paths without any endpoint arm size cap or
marker-cut robustness premise. The only requirement on
unused path positions is the earlier actual palette/gap rule.

Without such a split singleton group, failure of this
particular contact criterion can occur only with two
balanced clean grouped boundary branches and with fixed
grouped lambda-offset all ones. Indeed the complement
of the weight-three set among odd words is the set of
weight-one words. Its only complementary even shift is
1111, verified by Lean. This is a statement about a selected
legal lower transfer, not a claim that actual noflow exists.
An extra independently variable offset in ANY proper
nonzero quotient class therefore also excludes this
exceptional geometry.
