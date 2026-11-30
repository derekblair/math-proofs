# Two-ended five-mark relay after eliminating a repeated sole mark

## Scope

A physical cubic marked tree has this corridor: the three consecutive
spine vertices have off-spine twigs respectively monochromatic x, an
arbitrary rooted twig on exactly {x,y,z}, monochromatic x. The two
exposed exterior arms at the ends both carry all five marks other than
x. Assume every terminal cut has size at least four. These are the two
common-edge, repeated singleton (1,5) endpoint configurations.

Using the prior robust five-mark theorem and prior exact pair-period
repair, this packet proves a six-flow for the **entire family**.
Fourteen of the sixteen live middle transfer/cut types are handled
by small relays directly. The two exceptional types force a clean
common clade in each exterior arm, enabling an exact reduction to
fewer exterior labels. No argument bounds the original size of the
middle twig, the exterior arms, or the connector shell paths.
This does not resolve other exterior partitions or larger middle supports.

## Exact relay, both color ports retained

Normalize the left exterior stem hue p=1 in the Klein four group; q is
the right exterior stem hue. Let a and b be the two actual corridor
edge hues, requiring a≠p, b≠q, and a≠b. The middle stem hue is a^b.
The two x twigs contribute exactly p^a and q^b at x, independent of
their monochromatic shape. For each true normalized middle coloring
apply a palette sending its stem label to a^b, and keep it exactly when
its x-load is (p^a)^(q^b). Record its two remaining loads at y,z and
the exit hue q. This gives the actual relay relation at p=1.
Palette covariance supplies any p. A two-terminal replacement relay
whose exact relation is a subset of this relation lifts every one of
its colorings to the original corridor, with the two actual outside
hues and all six actual loads unchanged.

A replacement relay is a path of physical forks on which each off-path
twig is on y,z or one of them. We retain the actual exterior arms.
The two primary data coordinates are the hue-and-load relation and
the full pinned cut mini-matrix: for each of four choices of binary
sides of y,z and each of four choices of binary sides L,R of the two
exterior root vertices, minimize the cut contribution throughout
the original three corridor vertices and their off-path twigs, with
x free. This includes both exterior interface edges, excludes the
interior edges of the exterior arms, and counts monochromatic x
twigs by their exact 0/1 costs. For a replacement, compute the same
4×4 entries without x. Clip both at two. Each exterior arm contributes
at least one on any nontrivial cut of the five retained labels because
the arm is a connected full-support tree. Thus if the replacement
matrix pointwise dominates the original clipped matrix, the replacement
is robust: otherwise a cut of size below four would have corridor cost
at most one, and the original corridor could do no worse at those
same endpoint pins. Optimizing x in the original is legal, since
all five retained labels are unchanged and already separated. Invoke
robust five-mark flow and lift through the recorded relation.

## Finite exact types and physical witness relays

The pinned prior exact ordinary four-mark profile/cut catalogue is
the predecessor file four_mark_16digits.txt. Restrict its all-support-
three rows to x,y,z and relabel the active names in all ways. This
captures all physical middle trees, without a multiplicity bound.
An exact bidirectional pair translation period on a physical twig
is already solved by the prior merge-and-restore robust five-mark
lemma. Furthermore, the original singleton x cut is at most
2+c_x(0): give all corridor vertices and both exterior arms the
off-x side, so only the two x twig stems and the middle branch's
pinned c_x(0) can contribute. Hence c_x(0)<2 is not robust.

The 372 labeled exact middle states thus leave 75 states, which reduce
to 16 distinct exact transfer-and-clipped-cut types. The producer
generates actual rooted one-/two-mark twigs that realize all twelve
small catalogue types, and closes their literal two-port concatenation
recurrence. The 32 distinct combined transfer/clipped-cut states
are reached at lengths 0 through 4 with counts 1,6,14,9,2.
Twelve middle types, covering 63 of the 75 live input states, have
explicit matrix-dominating relays, listed in WITNESSES.txt. No
assumptions about either five-mark exterior arm's size or color
profile are used. The independent code verifies the literal
witnesses by fresh rooted-color and pin enumeration and derives the
target types independently from the pinned original table.

## From twelve to fourteen types: clean clades

For these extra comparisons a candidate has only specified deficient
matrix entries, always replacement cost one versus clipped original
cost two. At any violating five-mark cut its two exterior arms must
therefore each contribute exactly one. A full-support rooted arm
with a fixed root side can pay one internally only by assigning the
entire opposite side to one rooted clade below a cut edge: delete
that unique crossed edge and every remaining internal vertex and
leaf on each component follows its pin. Hence the set of labels on
the opposite side is the entire exact label set of one rooted clade,
with no occurrences outside. Call such a label set a clean clade.
Within a tree these sets are laminar, since rooted subtrees have
nested or disjoint leaf sets and the labels are exclusive.

Matrix indices group y/z sides as little-endian 0,1,2,3, then endpoint
pins L,R as 00,01,10,11. For both extra types the literal y-z cherry
relay has deficient entries 3 and 12. Both y,z are opposite both
exterior roots, so if that relay is not robust, there is a common
proper clean clade set S containing y,z in each exterior arm.
The two-fork y-then-z singleton relay instead has deficient entries
6 and 9. Now y and z are on opposite sides and the endpoint pins are
opposite, giving two *complementary* clean clade sets T and T^c
across the two arms, each containing one of y,z. For each exterior
arm its indicated one of T,T^c intersects S and cannot contain S
(it omits one of y,z). Laminarity forces both T and T^c inside the
proper set S, impossible. Therefore at least one of the exact
replacement relays is robust. Their two checked middle relations
are the width-seven type starting 5162... and the width-five type
starting 6273... in WITNESSES.txt.

## The two exceptional types force clean common clades

The narrow width-five transfer starting 5162... (different from the
width-seven type) admits the same cherry relay with deficient entries
3,12. The width-eleven transfer starting 2332... admits a physical
single-fork relay with those same deficiencies, and two other relays
with deficient entries 7,8 and 4,11 respectively. The latter force
a common clean clade Z containing z but not y, and a common clean
clade Y containing y but not z, respectively. These each lie inside
the first common clean clade S as above; they are disjoint by
laminarity. If any of S,Y,Z has size two, its two physical exclusive
rooted realizations are disjoint equal-pair twigs, so the prior
robust five-mark pair-twig repair already applies. For the completion below only the existence of S is needed; the
additional clean subclades are optional stronger consequences.
The small library constructs proved positive witnesses and necessary
cut conditions, not a census of every possible physical five-mark relay.

## Eliminate the complementary shell exactly

A common clean set S is represented in each exterior arm by one
actual rooted subclade containing exactly all its S-labeled leaves.
These subclades are disjoint across the two arms. The two-rooted
subclades carry every label in S. If |S|=2 the prior two-pair
repair gives a flow directly. Otherwise S is proper and has size
three or four. From each S-clade stem to the old corridor, the
only off-path twigs use the complement of S; those paths each
have at least one fork, since the original arms carry every
outside label. Refer to these two paths as the shell.

Pin both exterior S-roots and the old relay ports. For every fixed
assignment of binary sides to y,z, freely assign sides to the
omitted labels. Minimize the sum of the left connector, old relay
and right connector matrices over the shared endpoint pins and
the common side choices for the complement. The old relay has
already minimized x. The right connector matrix is transposed
because both connector profiles are computed from the S end.
In series this sum simply adds two artificial subdivisions
at the junctions; optimizing their pins leaves the exact mincut
unchanged. All stages may clip at two in the final computation
because the two full-S arms each contribute at least one to
each nontrivial S-cut. Such a cut separates actual labels of the
original, whatever the omitted labels choose.

For the colour transfer, suppose the two S stem hues are a,b.
Compute colours along each original connector on its actual
stem hues to get relay port hues p,q and complement marker
loads. Require equality of the two complement load words. Apply
the old relay at p,q; its feasible y,z records already guarantee
zero at x. The resulting relation on outer ports a,b is exact,
not a lifted surrogate approximation. When a replacement flow
comes from a smaller graph, choosing these jointly attainable
records and literal paths restores every omitted label with
zero load.

### One complementary mark

Every off-path twig on both connectors is monochromatic c.
If the path has n such twigs, pin both interface neighbours off c.
The cut with just c marked ON can either put all n forks off c
(cost n) or all on c (cost two end edges). Therefore robustness
requires min(n_left,2)+min(n_right,2)≥4 and each n≥2.
Once n≥2, any pair of nonzero endpoint colours is attainable:
in two fork steps there is a three-hue proper-colour walk
between any endpoints, and thereafter the complete reachability
relation is stable. The total c-load is their xor by telescoping.
For each side of c the two-endpoint cut table is fixed after two
forks. With c OFF it is (0,1,1,2); with c ON its complement
(2,1,1,0). Equal endpoint pins opposite c require either two
mismatched pendants or two trunk edges, and the other entries
follow by giving every internal fork side c.

Composing these two connector tables with the width-five relay
raises it to the already closed width-seven relation and keeps
the same cut matrix. Composing with width eleven keeps both
relation and matrix unchanged. The two independent finite
calculations check these identities.

### Two complementary marks

Up to the prior pair-twig repair there is at most one off-path
twig with exactly those two complement marks across both
connectors: all such off-path subtrees are disjoint. Every
other off-path twig is monochromatic. The pinned catalogue's
entire labelled small cap/profile basis has twelve entries,
each realized by the explicit physical tree also used by the
independent checker. Iterate the normalized exact two-port
transfer and clipped mincut tables for a connector from the
empty word using these twelve rooted twig states. Track which
complement labels occur and whether the one pair-twig allowance
is used. This closure saturates at 90 total states after
layers 1,12,21,22,12,6,7,6,3. It covers unbounded connector
lengths; the second algorithm independently prepends rather
than appends and implements the exact relation with actual
leaf colours.

Any actual robust instance must pass a simple complement-only
cut test. For each of the three nonempty subsets of the omitted
pair, keep all S labels and x, all old central corridor vertices,
and both endpoints of either connector off the selected side.
The only cost is the sum of connector entries on those pins;
it must be at least four. These entries were clipped at four,
which loses no information for this test. Require also that
the two complement labels occur, and the combined pair-twig
allowance is respected. There are 3,407 ordered connector state
pairs after these gates. For the width-five input they create
exactly the two already closed width-seven and width-six
relay types. For width eleven they create exactly the same
width-eleven relay type. This is a comparison of the complete
relations and cut matrices, not just cardinalities.

## Complete the width-eleven case

When the first common S has size four, the singleton-shell
reduction keeps the width-eleven type. Its one-fork relay
either gives a robust smaller graph, which solves and lifts,
or forces a further proper clean common S' containing y,z,
by the same entries 3,12 on the now size-four label set.
If S' has size two, use the original pair repair in the two
actual S' branches. Otherwise S' has size three. The additional
omitted singleton occurs only along the two new connector paths
outside these S' clades (no label is introduced by the argument).
Its singleton cut in the original tree again forces at least two
forks on each path. The exact singleton-shell argument leaves the
same width-eleven relation and matrix. If the first clean set
already had size three, the two-complement closure gives the same
conclusion directly.

The two remaining S-roots thus each carry exactly three marks
y,z,w, joined by the exact width-eleven relation with all removed
labels already zero. Choose their stem hues 1 and 2 respectively.
Both can give w scalar load 3. More generally, if a rooted twig
has leaves both of a chosen binary side and of its complement, its
selected-side scalar menu contains both hues other than its own
stem. To see this, induct on the mixed twig. If the children are
oppositely monochromatic, switch their two hues. If only one
child is mixed, use the induction menus under the two possible
orientations: if the other child contributes zero, the mixed
child can yield the opposite child hue; if the other child is
fully selected, add that other hue to the root stem hue supplied
by the mixed child, giving the mixed child's stem hue. If both
are mixed, with stem hues 2 and 3 the two menus {1,3} and {1,2}
have xor sums including both non-stem hues. Palette covariance
gives any root stem. This proves the scalar claim.

After w cancels, the resultant pair of y,z loads has xor
1^2=3. The explicit width-eleven relation contains all four
ordered pairs with xor 3 when the ports are 1 and 2; so the
literal corridor achieves those two actual loads. Together with
the two S arms the original six marks all balance. This ends
the width-eleven case and proves the complete family.

## Replay

Run `LEAN=/path/to/lean bash replay.sh /path/to/four_mark_16digits.txt`.
All four Python checkers pin its original SHA256. Ordinary Lean checks
the finite complement/laminar implications, scalar hue arithmetic, and
the width-eleven target records, not the graph proofs or Python closures.
