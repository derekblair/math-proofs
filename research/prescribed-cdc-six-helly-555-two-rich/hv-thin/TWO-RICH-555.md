# At least two own-support-rich arms at a (5,5,5) common center

All actual marks appear in at least two of the arms and every cut
separating marks costs at least four. Each rooted arm misses one
distinct mark. The existing near-full two-H theorem, arbitrary
third arm, disposes of any two H-complete arms. The separate
two-V-only packet disposes of two V-only arms. The three-rich
result already treats all-three-rich centers. The remaining
configuration has one H-complete arm A, one V-only arm B,
and one thin arm C. All support sizes are five.

Write x for A's private label (missed by B), y for B's
private label (missed by A), and z for the label absent
from C. The other three labels are common to all arms.
Use stems A,B,C for the colored arms as well. On the third
profile write actual loads A·p + C·v.

Choosing complete H variation along C and the V variation
along B suffices whenever the third profile realizes
(p_x,(p_y+v_y)) equal to the suitable two anchor bits h_x
from A and b_y from B. At x and y only one of these
independent axes is available, giving exactly those tests;
at every other label both axes cancel the load, and both
corrections are even by total stem conservation. If h_x
takes both bits across full H rows, this always works:
p_y+v_y takes both values by the graphical affine hull
(the supported y and another mark supply a pure vertical
difference). Thus a noflow H arm has a FIXED h_x.

## H-only family and H with V at anchor h_x=1

A full H profile with no V is either a first rich birth
or formed by one V-only first birth plus one thin twig.
Any inherited H from an H child would supply V as well.
If the H-only arm has all h_x constant, then in its
V-only-predecessor case the twig's actual normalized v_x
is constant: guaranteed H anchors are the sums of an
arbitrary V column anchor p from the predecessor and an
arbitrary twig v. Tau-invariance forces its p_x to be
zero, so it is either x-absent or monochromatic x by the
exact affine hull. This gives a finite exact H-only list.

If the H arm also supplies V, use the two-V mixed projection
test first. Failure requires C to project to a three-label
quartet when grouping its three common labels together, and
all V column anchors of both rich arms to have private bit
zero. Of the three quartets, only one fails the H/V exit
with h_x=1, and only one fails with h_x=0. Both have the
small x singleton cut one, so the H cost at x must reach
three.

Trace the H-with-V arm back along its unique rich lineage.
If the predecessor already has H, under the normalized
fork its row with parameter h and twig point (q,b)
guarantees parent H row anchor h+q and V column anchor
h+q+b. At x the former must be the prescribed h_x and
the latter 0. Thus b_x=h_x is constant. Tau gives q_x=0.
The predecessor has the same prescribed h_x and all its
V anchor bits zero at x (if it has V). In the h_x=1
case every inherited twig is monochromatic x.
The true mono attachment preserves clipped cuts and
color shapes after at most two repetitions (see ordinary
Lean Mono.lean and the explicit earlier derivation).
First rich births and one-step V-only predecessors with
mono or absent twigs therefore give all needed finite
h_x=1 candidates together with original H-only modes.
No pure pair period can occur in a genuine noflow by
the induction hypothesis for merged robust five.

The fixed-x complete finite H family produces 7242 oriented
states after the relevant singleton cut gate. Of 357002
compatible H/third profile pairs, 1509 masks permit any
appropriate V column; the exact V subset trie inspects
10347 leaves with no color-disjoint contender at all.

## H with V at anchor h_x=0

By the same anchor equalities, every inherited twig on an
H0-with-V lineage omits x. The rooted singleton cost at x
is preserved by such an attachment: the twig contributes
(0,1) on the pair of cuts, giving new first cost
min(4,c_x,2+c_complement)=c_x. Thus c_x>=3 can be imposed
from the actual first origin. Start with H0 or H0-with-V
first births and the valid one-step V-only birth plus
monochromatic/absent twig forms. Preserve the exact color
point sets, cap cut pairs conservatively, and use every
exact x-absent thin five-profile type. Keep the requisite
complete-H0 and complete-V0 property throughout. This
is exhaustive by the inherited-anchor argument; a lost
property on a lineage cannot reappear later in a root
meeting the actual nonflow constraints.

The x-absent saturation has 411 total profile orbits
(409 H0-with-V, two H-only origins) and 3835710 exact
fork products. Testing the 1448 relevant orientations
against 83984 compatible thin-third contexts yields
not even one permissible V column in an opponent
no-match mask.

## Terminal color predicate

For each exact first and third arm and small local option
(x,y,t1,t2) of the third, forbid the opposite B slice at
y from intersecting the H slice at x after XOR-shifting
the two common t label coordinates. The first shared
coordinate z must match without any shift, because it
is missing from the third arm. The last shared coordinate
is forced by the center stem sum. Thus a color-disjoint
opponent must be contained as a 256-bit point subset of
this allowed mask. Index the exact literal V-only birth
profiles by a mandatory V column then a membership trie.
At leaf tests use all complementary cut pairs under
conservative upper costs. Thin third profiles are
exhaustive literal ordinary-five support5 catalogue rows;
the mixed-deficit bit mask and singleton costs are used
only as necessary filters.

This proves (5,5,5) with at least TWO rich arms.
It leaves the at-most-one-rich (5,5,5) and the one-full-
support Helly problems open. The large exact searches are
C++; Ordinary Lean checks the stated local anchor, paired-cut,
mono saturation and small projection/skeleton conditions.
