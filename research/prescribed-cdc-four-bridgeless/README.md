# Four prescribed circuits with tree complement, without a cyclic-cut promise

**Theorem (computer-assisted).** Let G be a connected bridgeless
loopless cubic graph and S the union of four vertex-disjoint
circuits, with G−E(S) a spanning tree. Then G has a circuit double
cover containing all four prescribed circuits. This does not
assert five colors globally and does not assert a nowhere-zero
4-flow on every quotient G/E(S). No case with five or more
prescribed circuits, or with arbitrary non-tree complement, is
claimed.

The accompanying all-sizes four-mark state certificate proves
the cyclically four-edge-connected case with a quotient 4-flow.
The refinement here reduces all smaller cuts, including the
exceptional capped atoms just beyond the published bound
in [Li, Hao, Luo and Zhang (2025), Theorem 1.6](https://www.sciencedirect.com/science/article/abs/pii/S0012365X25001232).

## Exact relaxed state check

Use the four-mark tree model in the accompanying certificate:
root two branches at a dummy midpoint of any tree edge. Each
rooted state consists of its attainable xor profile R in the
first three marked groups with stem color 1, and sixteen clipped
cut capacities b(I), one for each set of labels I with parent
fixed on side zero. Branch pairing joins the profiles by equality;
it gives zero total marked xor exactly when the profiles intersect.
The relevant minimum code for terminal separation I from its
complement is the lesser of b_A(I)+b_B(I) and
b_A(I^c)+b_B(I^c). The same subset is checked twice by using all
proper nonempty I, so no choice of midpoint side is lost.

The 2,871 canonical nonfull states have no disjoint-profile pair
even under this weaker requirement: all fourteen cut sums are at
least three, and up to two distinguished labels may have cut sum
three on their singleton subsets or complements. All other cut
sums must be at least four. Checked exactly in relaxed_four.cpp:
for a disjoint pair, gather all masks whose sum is below four;
discard immediately if some is below three or not a singleton or
complement; otherwise accept only if all low masks can be charged
to at most two distinct exceptional labels. There are zero.
Every relative permutation of the labels is tested. A full
profile is absorbing and intersects every actual nonempty profile.
The smaller 584-row table of componentwise cut upper bounds is
included as an optional consistency check: its cut vectors also
exclude all such bad pairs after stabilizer completion, but the
proof here uses the exact table.

## Port-by-port gluing

A cyclic cut means that each shore contains a circuit; a
2- or 3-edge cut in a bridgeless graph has connected shores
because each induced component needs at least two departing
edges. Cap each shore by a vertex representing the other shore,
with one cap port for each cut edge. This is connected contraction
and preserves bridgelessness; remove internal loops from contraction
but retain physical parallel edge IDs.

In any cover of a capped shore, a circuit visits a cap vertex
at most once, so removing the cap exposes precisely one path
per traversal (possibly length zero when two ports have coincident
old endpoints). At a cubic cap each of the three unordered pairs
of ports occurs exactly once: writing the three turn counts,
the three sums on the physical ports are all two. At a degree-two
cap the unique pair occurs twice. Glue paths in corresponding
pair occurrences across the cut. Each new member is simple because
its two paths are simple on disjoint shores; the cut edges and all
internal edges are covered twice, and untouched internal circuits
remain. If the cut meets a prescribed circuit twice, its retained
shore path is the prescribed capped circuit for that port pair on
both sides and those two prescribed occurrences are glued together.
An originally required circuit is thus restored exactly. For a
cut disjoint from S, none of the prescribed circuits uses the cap.

## First remove all short cyclic cuts meeting S

There is no 2-edge cut meeting S: a prescribed circuit crosses
an edge cut evenly, and if both edges were in S the tree would
not cross. A cyclic 3-edge cut meeting S meets one prescribed
circuit in exactly two edges; its one remaining edge is the
sole tree crossing. The induced tree on each shore is therefore
connected. Cap that shore by a cubic vertex and close the
prescribed path through its two S ports. Its new tree adds only
the third cap edge and cap vertex, so is a tree. Each side has
at most four prescribed components, and both capped graphs are
strictly smaller because both old shores contain a circuit.
For fewer than four components use [Hoffmann-Ostenhof, Zhang
and Zhang (2019), Theorem 1.4](https://doi.org/10.1016/j.ejc.2019.06.006);
if a shore still has four, recur. Glue exactly as above.

This stops by descending graph order. It suffices to cover each
resulting instance G0, with four prescribed components and
tree complement T0, having no cyclic cut of size two or three
that meets its current prescriptions. G0 may be a loopless
cubic multigraph (a capped prescribed digon is allowed).

## Split remaining short cyclic cuts disjoint from S

Starting with G0, split every remaining cyclic 2- or 3-edge
cut. These cuts can all be taken disjoint from the currently
retained prescribed circuits. More precisely, every current
piece is a quotient of G0 by a collection of disjoint connected
vertex sectors, each such sector collapsed to a cap hub and
its internal edges deleted. Each cap sector contains an entire
original prescribed circuit. The assertion is initially
vacuous. For any split, both shores in the current piece
are connected. Their preimages in G0 are connected because
collapsed sectors are connected and the joining edges lift.
Either a cyclic shore includes no cap (its cycle is literally
present in G0), or one of its cap sectors supplies its original
prescribed cycle in that preimage. Its boundary cut consists of
the same physical edges as the piece cut.

It follows that a short cyclic cut meeting a current S circuit
would lift to one meeting S in G0, which is forbidden. The next
short cyclic cut is therefore disjoint from S. Both preimages of
its two shores contain some full prescribed component: they
are cyclic, T0 has no cycle, and no prescribed component is
split by the cut. On either recursion branch, replacing the
other preimage shore by one new cap gives a sector disjoint
from the surviving old sectors. This proves the invariant.
It also proves that in each resulting atom the number h of cap
vertices is at most 4−k, where k is the number of real
prescribed circuits retained in that atom. Each split decreases
order (no retained loops, and a cyclic shore therefore has
at least two vertices), so the process terminates. Every atom
is bridgeless and has no cyclic edge cut of size at most three.
All noncap vertices are cubic, and cap vertices have degree
two or three according to their originating cut.

## Cover each atom

For an atom with k>0, let F be the induced portion of T0 on its
uncollapsed physical vertices. It is a nonempty forest of c
components. The remaining graph H after deleting its real
prescribed edges is connected: contraction of original
T0 vertices still maps any original tree path to a walk.
If e_h counts edges between two cap hubs, count H's edges
from F and cap degrees, subtracting the double count e_h.
Its cycle-space rank is exactly

    ε(H) = sum(degree of cap hubs) − h − e_h − c + 1 ≤ 2h.

Degrees are measured with physical multiplicity; every cap
edge belongs to H, since S avoids all these cuts. For k=1,
floor(ε+(5/2)k)≤8 because h≤3. For k=2 it holds except if
h=2 and ε=4, and for k=3 except if h=1 and ε=2. At k=4,
h=0 and ε=0, so use the already verified cyclically
four-edge-connected all-sizes theorem.

In either exceptional case, equality ε=2h forces every cap
degree to be three, no edge between caps, and F to be
connected. Replace each cap by three new distinct leaves
on its three edges and mark those together as one virtual
group. The resulting H model is one trivalent tree with
exactly four marked groups: k real ones and h virtual ones.
The identified quotient is precisely the atom after
contracting its real prescribed circuits; the virtual
identification restores the original cap vertex.

A cut of that quotient pulls back to an atom cut that puts
all vertices of each real prescribed circuit together.
Nonempty proper marked subsets put at least one real or
virtual label on either side. The atom is cubic here. If
both shores are cyclic a cut has size at least four. If one
shore is a forest, its cut size is its order plus twice its number
of forest components; explicitly it is
|shore|+2c_shore. Hence a cut of size at most three then
forces that shore to be one vertex. A singleton shore
containing a marked group must be one of the virtual caps:
a real mark is an entire circuit with at least two vertices.
Thus all marked cuts have size at least three and only the
h≤2 virtual singleton marks (or their complements) can have
size three. The relaxed table above supplies a quotient
nowhere-zero 4-flow. Apply the 2019 Theorem 3.1 to get a
prescribed 5-CDC in the atom.

Every remaining k>0 case falls under Li–Hao–Luo–Zhang
Theorem 1.6 with the actual connected complement and the
stated cycle-space rank; their possible Petersen exception
still gives a CDC and is harmless here. Atoms with k=0 need only the classical small cubic case, not the
recent ordinary CDC theorem. If such an atom retains physical
vertices, its cycle rank is at most 2h≤8 by the same forest count.
If it retains no physical vertex, there are at most four cap hubs
of degree at most three and the same bound holds. If all degrees
are two it is one circuit, handled directly; otherwise suppress
degree-two caps. This leaves a connected bridgeless cubic graph on
2(ε−1)≤14 vertices. Suppression preserves absence of cyclic 2/3
cuts because such a cut lifts by choosing representative edges
of its paths, and each original side's cycles lift. A loop would
make its cubic vertex's third edge a bridge. Parallel edges force
a cyclic 2-cut on their two endpoints unless the graph is the
two-vertex theta, covered by its three digons. The remaining graph
is simple and cyclically four-edge-connected.
[Hong-Jian Lai, Proposition 3.2 (1995)](https://math.wvu.edu/~hlai2/Pdf/Hong-Jian_Lai_Pdf/034-JGT_1995.pdf)
gives a nowhere-zero 4-flow at this order or a contraction to
Petersen. By the argument in 2019 Corollary 4.8, a
cyclically-four-edge-connected cubic graph contractible to
Petersen is Petersen itself. Both rank-two-flow graphs and
Petersen have classical circuit double covers, which lift across
suppressed paths.

Finally reverse both cut decompositions, gluing circuit
paths by their port pairs. The obtained literal circuits
contain the original prescriptions. The procedure does not
need a common five-color palette on different atoms. A
duplicate circuit cannot persist in the final cubic graph:
it would saturate the two edges it uses at any vertex,
leaving no admissible circuit through the third edge.
This yields the desired unrestricted prescribed CDC. QED.

## Exact computational and Lean checks

The [exact certificate](../prescribed-cdc-four-circuit/README.md) supplies the rooted state table.

The independent checker for this extension expands the previously
verified exact four-mark table. It allows up to two arbitrary virtual
labels, tested in a permutation-invariant way at each pair. It checks
65,822,120 such relative pairings, every one realizing zero. It also
checks that the first-three-profile XOR sumset has at least 60 values on
every relaxed robust pair. Only its zero conclusion is used here.

The companion numerical certificate compresses the exact table to 584
canonical color profiles with per-coordinate cut upper bounds, taking
maxima over every permutation that stabilizes the profile. The clipped
cut recurrence is monotone, so the upper-bound certificate gives
a separate check. The included Lean `FourMarkNumeric.lean` runs this
numeric audit with `native_decide`, including leaf support, closure,
all relaxed zero-demand pairings, and all demands in the original
robust model when the stem value may be chosen. This uses
`Lean.ofReduceBool` and `Lean.trustCompiler`. The sibling [abstract
induction](../prescribed-cdc-four-circuit/README.md) is axiom-free.
`SmallCutArithmetic.lean` proves the cubic port multiplicities, the
rank-bound exceptional cases, and the small-order reduction
arithmetically. The geometric graph decomposition remains a written
proof, not an end-to-end Lean formalization.

The stronger [fixed-edge relative boundary theorem](../prescribed-cdc-four-boundary/BOUNDARY.md)
uses the exact table with the nonrelaxed cut hypothesis; it is not a
claim for this weaker hypothesis. See replay.sh for source-only
verification; the full table is reconstructed from sibling shards.

### Classical small atom: explicit Petersen cover

Label outer vertices 0 through 4 cyclically, attach spokes i–(i+5),
and order the inner cycle 5,7,9,6,8. A literal ordinary CDC is

    (0,1,2,3,4)  (0,1,6,8,5)  (0,4,9,7,5)
    (1,2,7,9,6)  (2,3,8,5,7)  (3,4,9,6,8).

Each of the 15 edges occurs twice. A theta on two vertices has the
three two-edge digons as a CDC. Subdividing edges in a cover does not
change their multiplicities.
