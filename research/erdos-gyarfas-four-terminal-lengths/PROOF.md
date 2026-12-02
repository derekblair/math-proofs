# Four actual terminal lengths in every literal half-size two-pole

Let G be a minimum-order counterexample to Erdős–Gyárfás,
of order N. A literal two-pole H means an induced connected
subgraph of order n with 2n≤N, whose two marked portals
have internal degree exactly two, all others internal
degree at least three, and whose only external incidences
are at these two portals. Write S for its actual simple
terminal path-length spectrum and D={4,8,16,…}.
This includes all disconnected exterior pairings in the [disconnected exterior setup](../erdos-gyarfas-disconnected-exterior/PROOF.md)
but does not rely on their special offsets.

**Claim. |S|≥4.** The three-length exclusion below is a
finite, exact certificate of a bounded-length route cover,
not an enumeration over bounded graph orders.

## Local repairs

The two-copy ring with one identified seam and one edge
has order 2n−1<N and forces (2S+1)∩D; paths in distinct
copies are chosen independently. Only one vertex is
identified, so this repair is simple for adjacent terminals
as well. Thus S has both parities, ruling out |S|=1.

When H is biconnected, we also have S∩D by identifying
the portals. If they are nonadjacent they have at most one
common neighbor (else C4). With none the fused vertex has
degree four and no deficit is created. With one it has
degree three, and its one mutual neighbor can lose one
degree and become the only degree-two defect. If the
portals are adjacent, their other neighbors are different:
if the other neighbor coincides, that vertex separates
the portal triangle from the rest of H; the bare triangle
itself violates the degree condition at its nonportal.
Drop the loop after identifying the adjacent portals;
the fused vertex then has degree two and is the sole
defect. In either one-defect case double at that one
vertex only, at order 2n−3<N. No simple cycle traverses
both copies of such a vertex-glue. In the undoubled
identification graph, a simple cycle avoiding the fused
vertex was old. For a cycle through it choose an old
preimage at each of its two incident edges. If the
preimages coincide this is an old simple cycle; if they
differ it lifts to a simple old portal path of the same
length. The rest of the cycle is outside the fused
vertex, hence it avoids both old portals. The existence
of a dyadic cycle forces the latter alternative.
For nonadjacent portals, adding an edge separately at
order n<N yields (S+1)∩D. If adjacent, the length-one
terminal path exists, and length three cannot coexist
with it (it forms C4 with the terminal edge).

## Excluding two lengths by hand

The [earlier block-cut chain result](../erdos-gyarfas-pole-spectrum-growth/PROOF.md) gives at least t+1
lengths for t nonbridge blocks (each has both parities).
Hence a two-length pole is biconnected. Use the earlier
generic route bound with two lengths, at most one
stabbing point, no positive even deficit (both parities),
one chord at most, and at most two distinct P contacts
per outside component. It gives L+1≤6.

If portals are at distance ≥3, S has a unique even
length P∈D and odd length Q−1 with Q∈D. Because
2S+1 requires an opposite-parity pair, P+Q∈D, so P=Q
and L≤5 forces S={3,4}. A power ear must have
length two and span three (only positive deficit one).
The only two possible intervals along 0,…,4 are [0,3]
and [1,4]. Two equal intervals from different
components give C4. The two different intervals cannot
coexist: their crossing/backtracking route would have
deficit 2−2·2=−2 and lengthen P. Thus at most one
outside component covers two route vertices, and the
at most one chord covers two. Five needed incidences
cannot be covered.

If the portal distance is two, the odd member is three
by S+1 and L≤5, so S={2,3}. The only possible power
ear again has length two and span three, now interval
[0,3]. There is at most one such outside component
(equal intervals give C4), and it only contacts the
two portals. If it is present it consumes their one
available nonbackbone incidence; if absent any single
chord is insufficient. With the component present
any chord of required span two would overfill one
portal, leaving the interiors deficient.

If the portals are adjacent, S={1,L} with L even,
so L=2 or 4. The positive deficit L−1 forces a
power ear span ≥L+1, impossible. The only possible
chord is the terminal edge of span L, which cannot
give extra incidences at any interior path vertex.

## A compressed route cover for exactly three lengths

Each nonbridge block of a literal pole is itself a
literal half-size two-pole: the internal ports have
degree exactly two by the sole-defect minimality
repair; all external incidences are at those ports.
Thus the result just proved implies at least
3+3−1=5 lengths for an articulated pole (its block
chain has ≥2 nonbridge blocks). A three-length pole
is therefore biconnected and satisfies all the local
repairs above.

Let P be a longest terminal path of length L and Δ
its two positive deficits. Let e count the even ones;
e≤1. Any pair of strict ears with disjoint interiors
in the graph and pairwise disjoint closed route
intervals either makes four lengths (different
deficits) or forces S to be a three-term AP (equal
deficits). For nonprogression S the chords of P
together with one chosen power ear per outside
component therefore share a single stabbing vertex,
by the interval Helly property. In all cases the
generic packing bound allows two stabbing points.
Put p=1 unless S is an AP, and p=2 in that case.
The prior general bounds give
  chords ≤2p(e+1), outside components ≤2p(e+2),
  distinct P contacts per outside component ≤3.
Every path vertex needs one extra incidence, so
  L+1≤2p[2(e+1)+3(e+2)]≤52.
The exact integer domains below include all sorted
triples in 1…51 satisfying this bound and the
displayed local repairs (no |H| bound used).
The 82 admissible triples are frozen in
EXPECTED_PROFILES.txt: 12 adjacent, 3 distance
two, and 67 with distance at least three.

### Why a valid H gives a cover in the search

Keep the literal backbone and all its chords.
For each component Q of H−V(P), a literal strict
power-length ear (power of two ≥2) exists by the
prior arbitrary-degree cap result. Start by choosing
the two specific inside neighbors at the endpoints
of its witnessing boundary edges. If Q has a third
distinct P contact, choose any one inside neighbor
for that contact. Each Q has only two or three
distinct P contacts: at least two by biconnectivity,
at most three by the tree-metric contact theorem.
Inside endpoint choices are allowed to coincide.
The internal portion of the chosen power ear is a
path (possibly a single vertex), hence it extends to
a spanning tree of Q. Keep the minimal subtree
joining the chosen inside neighbors and the
chosen boundary edges. For two contacts suppress
degree-two vertices to two weighted arms of total
length k, the true power ear length. For three,
their minimal tree has a median hub; its arms have
lengths 1+(d_ab+d_ac−d_bc)/2, and cyclically, where
d_ab is the actual inside tree distance between
the a and b boundary neighbors. Zero inside
arms (e.g. coincident neighbors) are permitted;
adding the boundary edges makes all actual arm
lengths positive. The tree distance for the
chosen power pair remains exactly its original
internal path length.

For each contact pair at span z, the ear has
length z−δ with δ∈{0}∪Δ, because replacing its
route arc produces a genuine terminal path.
Therefore d_ab=z−δ−2, and all nonnegative
integer triangles of such distances satisfying
tree parity are explicitly catalogued in the
weighted-star items. There must be at least one
strict power pair; each possible such interval
is recorded. A true nonprogression candidate
can use the same stabbing vertex for all selected
items, since that is true for their actual chosen
power ears and chords; the solver may grant any
one of an item's listed power intervals. Reflection
of the route allows just one symmetry half of
the integer stabbing vertices. For progression
profiles the solver relaxes stabbing completely.

The resulting weighted graph only retains a
subgraph of the literal H. Distinct virtual
edges subdivide into disjoint real arms except
at the deliberate branch vertices, because
within an outside component they are arms of
one minimal tree and distinct components are
disjoint. The backbone and chords are literal
edges. Thus every simple weighted cycle and
terminal path expands to one in H, of the same
edge length, with no overlap across different
components. The retained skeleton need not
realize every length of S; it only must not
realize a forbidden one. It covers every route
vertex's extra incidence, because at least one
boundary edge at every actual Q contact was
kept and all chords were kept. Duplicate item
types (different actual Qs with the same weighted
star and contacts) can be omitted beyond one
without hurting coverage. Portal exact degree
two is enforced: each retains its single
backbone edge and at most one extra incidence;
coverage ensures it acquires that one.
For adjacent profiles the literal terminal
edge is reserved as its mandatory chord.

### Replay

`scout3.py` uses only the local repairs and length
bounds. `cover3.py` constructs the items and branches
on every compatible item incident to one uncovered
vertex. If a cover exists it must contain a choice.
On each inserted weighted edge, every new cycle
is checked by exact simple return-path traversal;
all actual weighted terminal paths are also
checked. Both exclusions are monotone on adding
items. Partial selected sets are memoized (the
weighted graph is determined by the set).
Every domain fails: **1,716 cover states, zero
surviving profiles**. Positive controls separately
find two hand-verified weighted covers when only
designated test contacts are required (on a C5
and a three-arm star on a fixed route). The theorem
runs always require every route vertex.

Thus |S|≥4 for every literal half-size pole.
In particular every nonbridge block of an
articulated literal pole has ≥4 lengths, and
its t-block chain has ≥3t+1; with t≥2 this is
≥7. Hence any literal pole with four, five,
or six terminal lengths is biconnected,
without a relative partner-size condition.
No full conjecture result, Lean formalization
or actual dyadic-free witness is asserted.
