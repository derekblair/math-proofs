# Isolated 14/14 with one unmarked owner

Scope: Erdős #151 order62, dG(w)=12 and rC(w)=9, induced
old ambient/core link both 14, three remaining ghost
neighbors ambient-isolated in the source frame. Exactly
one of the twelve owners is unmarked. This argument does
not assume that any ghost is core-inactive. It proves
capacity-safe receipt in stated slices, not the whole case.

## Structural and counting bridge

Each marked owner has one singleton-lone A column. The
single unmarked owner can be the lone endpoint of at most
one Cp column; write f in {0,1} for this count. Every B
column consumes private slots at two unmarked owners, so
there are no B columns. The other two-owner columns, D,
are lone at both endpoints. A=11 and J=11+f. Write
P=D+f. Every other exterior column has support at least 3.
At order62 there are 49 exterior vertices, so their count
is 38−P. The exterior occupancy bound I<=104 gives
21<=P, and incidence excess above 3 per other exterior
column equals P−21 minus the total ambient stock deficit
104−I. The last equation follows from
I=11+2P+3(38−P)+excess.
Thus at P=21 all 17 such columns are exact triples and
all twelve owners have ambient degree12.

For an old owner define its known lone degree L(u) as
its A incidence (0 or1), its D degree, and its own Cp
lone incidence, if any. Its core is nonempty, so L(u)≤4.
If L(u)=4, core degree is exactly8, ambient degree12, and
all remaining exterior incidences are core. The ambient
link induced on its eight core neighbors is marked by
the ordinary monotonicity bridge. The root w has degree
d(u) in this ambient link, and each exterior column
contributes a mask on the old chart neighbors.

If Cp meets a saturated old at its nonlone endpoint, it
contributes a prescribed zero-mask core neighbor there:
a lone incidence at its other owner rules out ambient
adjacency between its two owners. The far-link property
forces d(u)=2. There is at most one such target; if Cp
targets a ghost or is absent, no prescribed old mask.
If it meets an unsaturated old at its nonlone endpoint,
its only effect in the relaxation is one fewer ambient
slot for larger columns at that old.

## Certified receiver conclusions

Each larger support is projected to its old owners,
forgetting all ghost labels. All-old independent supports
on saturated olds are impossible: because their
incidences are all nonlone, the column could be added
to the maximum clean set N(w). Otherwise use all
permitted old projections, even if the projection has
no actual extension to the ghosts. One marked ambient
eight-link atlas choice at every saturated old fixes its
multiset of local masks. Coherent large columns must
satisfy all mask counts and the exact number of columns.
At a deficit-one old, require only its ambient large
column incidence rather than an unknown atlas.

* P=21 and all olds saturated: across all 29 chart/zero-
  mask-target cases, 21 exact rational Farkas rays and
  8 empty atlas lists force a BASE unit receiver.
* P=21 and exactly one deficit-one old: 272 exact
  lower-charge bounds, 79 empty lists and 1 exact
  Farkas ray across all 352 chart/slack/target cases.
* P=22 and all olds saturated: 42 exact lower-charge
  bounds and 16 empty lists, across both degree-stock
  cases and all zero-mask targets. At I103 all 16
  large columns are triples; at I104 there is exactly
  one quartet.
* P=22 and exactly one deficit-one old, I103: all
  352 cases covered by the same mixed policy, allowing
  the sole missing ambient incidence at an old slack
  or at a ghost. For I104, 45 relaxed cases remain.

The BASE units and mixed weights are exactly the
existing ones from the all-marked policy (not new
receiver capacities). A competitor adjacent to source w
must be another neighbor of w, and if it sends to the
same receiver u it must also be adjacent to u. Every
ghost is ambient-isolated in this source frame and
therefore cannot be such a competitor, active or not.
Every saturated old has core degree8 and is not a
positive rank9 source. Thus at most the one slack old
can compete, and where u misses it the receiver sees no
competition at all. Baseline units, independently placed
mixed units/extra kind5 half, and degree-at-most-one
H14 weights can be mixed as already kernel-checked
in the adjacent H14MixedSlots/H12Kind5Mixed modules.
The finite objective uses one best label per receiver,
not multiple payments on one slot.

Projected stock relaxation treats larger columns as
nonnegative real multiplicities; exact signed functional
certificates are discovered by an optional LP solver and
verified independently using fractions. These are paper
host-to-model reductions and exact finite arithmetic,
not end-to-end Lean.

## Consequence when the sole unmarked owner is old

If all olds have L=4, the total old D degree is T=28−f.
The ghost D-degree sum H is at most17: into the eight
marked old owners its cross total is at most 8+2(3−s),
where s is the number of ghost–ghost D pairs; the sole
unmarked old can add at most3 true D crosses (each ghost
marked); adding back 2s gives17. Thus
2P = T+H+2f <=45+f, so P<=22 except possibly f=1,P=23.
That exceptional profile would force H17, u D-adjacent
to all three ghosts, and no true TT at u (its D degree
is3, plus the Cp lone slot). The eight marked old degrees
are all3; equality of cross bound means all their
cross degrees are one or two, with exactly two double
owners for every nonadjacent ghost pair.

Exclude H17: in the induced D graph on the ghost marks
plus eight marked olds, each two-ghost double needs its
third D-edge at a singleton of the complementary ghost
type, and at most one such double of a given support
can be assigned to a singleton (K2,3). With s=0, six
doubles and just two singletons give insufficient residual
degree. With s=1, four doubles force four matched
singletons, equally split on the two incident ghost
labels; there is no singleton of the isolated ghost's
type. As in e14-isolated/ALL-MARKED-CAP, each matched
singleton's remaining D neighbor must be of that absent
type (marked triangle or K2,3 forbids other types and
second doubles). With s=2 there are two doubles; any
matched singleton has center type, and its remaining
D neighbor likewise has no possible type. This eliminates
P23. Hence the above exact checks fully discharge the
case with sole unmarked old and no old deficit.

## Replay

Run from this folder with the sibling atlas and
inactive-D19 exact checkers available:
  python saturated.py
  python one_slack.py
  python stock.py 1
  python no_slack_stock.py

The unresolved slices need extra structural gates:
more than one old deficit; I104/P22 with one deficit;
and higher stock when the sole unmarked owner is ghost.

## Complete saturated single-unmark family (both locations)

The preceding higher-stock concern for a sole unmarked
ghost is also covered by the generalized exact projector.
If a is the unmarked ghost, the contribution from the
other two marked ghosts to H after including both counts
of their mutual D edge is at most 11, by their at-most-two
common marked old D neighbors. The remaining contribution
to H is D_a plus the number of D neighbors of a among the
other ghosts, at most (11−f)+2 since w–a is lone. Thus
H≤24−f. The saturated old total is T=27, hence
P=(T+H+2f)/2≤26. If the unmark is old, the earlier bound
P≤23 already suffices; the optional analytic exclusion of
P23 is not needed for the finite charging conclusion.

For every P=22..26 use python no_slack_stock.py <P−21>.
For each surplus 0..P−21, all 29 chart/Cp-target cases
are certified (21 exact sufficient lower weights, eight
empty atlas lists). The projector enumerates each support
size from 3 to 3+surplus; its row for incidence surplus
allows any combination of oversize supports, not only one.
Together with P21 this supplies the full stated receiver
charge whenever exactly one owner anywhere is unmarked
and all nine old owners' known lone stocks are four.

## Root-retaining inequality valid without any marks

For any (not necessarily marked) owner u and any
independent set K of old chart owners, with u not in K,
let M be the number of exterior neighbors x of u
touching at least one member of K. Every exterior
neighbor of u not touching K can be kept with w and K.
In fact the star of exterior neighbors through u is
clean: pairs share common ambient neighbor u and
therefore cannot be lone; a triangle amongst them
makes K4 with u. The retained set {w}∪K is clean
because its spokes are all core and K independent.
There are no edges between the two sets by the definition
of the exterior and the exclusion of hits on K. This
gives
    M ≥ d_G(u)−12 + |K|−d_{G[S_w]}(u).
Count each exterior vertex only once, irrespective of
how many members of K it hits. In any future exact joint
LP, D, B, Cp, A and larger support columns all contribute
to M according to support, not the role of a particular
owner incidence. This is valid even for active ghosts
and unsaturated old owners. It is an independent gate,
not used in the projected proofs above.

P22/I104 with exactly one old deficit is now fully covered by the
ghost-labeled two-bank extension JOINT22.md. Consequently one old
unmark with exactly one old deficit is wholly covered (P≤22). One
ghost unmark with one old deficit and P≥23, or at least two old
deficits, is not resolved by this extension.

The single-unmarked-ghost exactly-one-deficit frontier is fully
covered at P23–25 by GHOST-HIGH.md. Together with JOINT22 and
the earlier stock banks, this covers every exactly-one-unmarked
source with all old lone stocks four or exactly one old stock
three and the rest four. No higher old deficit is asserted.
