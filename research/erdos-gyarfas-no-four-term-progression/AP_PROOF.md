# No four-term arithmetic-progression terminal spectrum

Let G be a minimum-order counterexample to Erdős–Gyárfás, of
order N. Let H be any connected simple dyadic-free two-pole with
two marked degree-two vertices, all other degrees at least three,
and order n satisfying 2n≤N. No hypothesis about literal containment
in G is needed. Suppose its actual simple terminal path-length set
S has exactly four terms. It is biconnected, by the [four-length
minimum](../erdos-gyarfas-four-terminal-lengths/PROOF.md) for individual blocks and the block-chain sumset bound,
and its portals are nonadjacent by the [preceding structural exclusion](../erdos-gyarfas-exact-four-structure/PROOF.md).
We nevertheless enumerate an adjacent control chamber before
using that exclusion. The target here is **only** the four-term
arithmetic-progression chamber, closed at every graph order.

## Candidate progressions

The prior half-size repairs give an unshifted dyadic hit in S, a +1
hit if the portals are nonadjacent, and a hit in the two-fold Minkowski
sum 2S+1 in all cases. Adjacent portals instead require path length 1
and exclude 3, since that makes C4 together with the portal edge.
The mixed odd offset forces both parities. If P is a longest actual
terminal path, of L edges, and Δ its three positive deficits, let e
count its even members, e≤2. Independent strictly shortening ears
with disjoint intervals and distinct interiors give ≥1 new length
for each ear; therefore there are at most three disjoint intervals
and three greedy stabbing points. The previous chord, power-ear
and contact bounds yield

  chords≤3·3(e+1),  outside components≤3·3(e+2),  contacts≤4,
  L+1≤9[2(e+1)+4(e+2)]≤198.

Thus progression domain parameters satisfy 1≤a<a+3d≤197, and
the necessary repairs and this precise parity-dependent length bound
are mechanically screened in ap_domains.py. The **20 exact**
progression domains have differences 1 (17 cases), 5 (2 cases:
(1,6,11,16) and (3,8,13,18)), and 11 (1 case: (4,15,26,37)).
The sole adjacent profile (1,6,11,16) is already excluded by the
separate adjacent-port theorem.

## Consecutive progressions never have L>39

For step one, Δ={1,2,3}, and an outside component has at most
three distinct P contacts: four would make the extreme tree-ear
deficit at least 4 by two triangle-inequality slack steps of +2.
Every component gives a selected strict power ear.

A chord may have span 2 or 4 (span 3 makes C4). Span-2 chords
with start gap 1 form C4; thus all span-2 intervals have pairwise
disjoint interiors and their positive deficits one add independently.
There are at most three. All span-4 chords have deficit 3, so must
strictly overlap each other; touching intervals also permit
independent replacements and would give deficit 6. Their start
gaps are at most 3; gaps 1 or 3 make C4 or C8 using the two
short disjoint route arcs. So pairwise gap 2 is obligatory and at
most two such chords exist. There are at most five chords total.

Fix a deficit δ∈{1,2,3} and one stabbing point for a group of
selected power ears with that deficit. Equal or nested intervals
would make an old cycle of twice the outer power-ear length,
forbidden. Thus starts and ends are strictly increasing together.
For the first right endpoint b, another interval starting at c≤b
has crossing/backtracking deficit 2δ−2(b−c), a nonnegative even
element of {0,1,2,3}. Its start must be b−δ or b−δ+1. If both
later starts occurred, the earlier of these two starts would
have its interval end at least b+2 (its span is δ+power≥δ+2),
so those two later intervals would overlap by at least δ+1,
lengthening the crossing terminal route. Thus each group at
one stabbing point contains at most two ears. For δ=1 we can use
three stabbing points, giving ≤6. For δ=2 or3, disjoint or merely
touching intervals would have independent deficit 2δ>3, so
all intervals of that deficit strictly intersect pairwise and
one stabbing point suffices, giving ≤2 each. Overall there
are ≤10 outside components.

Every vertex along the route requires at least one nonbackbone
incidence. Counting two per chord and at most three distinct
contacts per outside component,
                 L+1≤2·5+3·10=40.
This excludes the six high consecutive progression profiles with
L=64,65,66,128,129,130. **Both wider-step nonadjacent profiles
remain** among the thirteen replayed covers.

## Representative tree metrics and actual weighted routes

At most four distinct P vertices contact any outside component,
by the preceding tree-rank-and-parity theorem. Keep the actual
witnessing inside endpoints of one selected strict power ear,
then select one neighbor for each remaining distinct P contact.
Choose a spanning tree of the component containing the ear's
internal path, and retain its minimal subtree on the chosen inside
neighbors. It projects to a weighted star for up to three
contacts, and to a quartet with four arms and optional internal
stem for four contacts. Repeated inside neighbors have zero
tree distance and zero arm lengths are allowed. Each original
boundary edge contributes 1 to its arm. If the stem is zero,
merge the two internal hubs. All actual compressed edges are
therefore positive lengths. Any actual candidate gives such a
representative for each outside component; all distinct contact
vertices remain covered. Every compressed simple route or cycle
lifts literally through disjoint arms, subtrees of different
components, and original path/chord edges. The retained skeleton
is not required to realize every element of S, only to avoid
forbidden simple terminal path lengths and dyadic cycles.

In detail, write g(i,j)=span(i,j)−d_T(i,j)−2 for the route
deficit of a representative tree ear between two ordered
contacts i,j, including the two boundary edges. The tree triangle
inequality gives g(i,k)≥g(i,j)+g(j,k)+2, and tree parity gives
g(i,k)≡g(i,j)+g(j,k) mod 2. For a quartet, write Δ={x<y<z}.
The adjacent rank has choices {0,x}, rank two choices {x,y},
and rank three choices {y,z} by strict nested rank increase.
If x is even, adjacency parity forces every deficit even;
the three ranks then must be all three values of {0}∪Δ_even,
so there is at most one possible matrix. If x is odd, both
rank-two entries are y: if both contributing adjacent deficits
are zero then parity rules out x, and otherwise the triangle
inequality gives more than x. The extreme rank-three entry is z.
The adjacent parities then have equal parity sum across consecutive
pairs, leaving only patterns 000,111,010,101 (1 denotes x).
Triangle and parity discard incompatible patterns. Thus at
most **four** pair-deficit matrices per four-contact set are
needed. This is directly checked in 110 finite small deficit
controls, without replacing the general rank argument.

For a candidate matrix, reconstruct the inside integer tree
distances. Try each of the three quartet splits ab|cd,
using arm a=(d_ab+d_ac−d_bc)/2, b=d_ab−a,
arm c=(d_cd+d_ac−d_ad)/2, d=d_cd−c,
stem=d_ac−a−c. Keep a solution only if all lengths are
nonnegative integers and every one of the six distances agrees.
This covers every minimal tree on four possibly coincident contact
neighbors: suppress unmarked degree-two vertices, partition at the
one internal branch edge if present, and use a zero stem otherwise.
Every allowed representative has at least one strict power pair.
Quartet contact sets are generated from that pair plus the other
two contacts, not from arbitrary graph orders.

The cover search keeps the route backbone, requires every route vertex
to receive a nonbackbone incidence, and enforces at most one
such incidence at either portal. If an extra incidence as a chord
or representative component exists, the exact item list includes it.
Duplicate item types may be dropped, since they cover the same
vertices, and every retained skeleton remains a subgraph after
expanding weights. The search covers an uncovered route vertex by
testing every incident item. It rejects literal dyadic cycles
and forbidden actual terminal lengths, checked in the weighted
graph by simple traversals. It also uses sound pairwise pruning:
two independent ears with separated or touching intervals add
deficits; for nested intervals their union plus the two leftover
arcs makes the cycle of length twice the outer span minus both
deficits; for strict interlacing intervals the crossing route has
deficit equal to both deficits minus twice the overlap, and the
two ears plus the two nonoverlap exterior arcs form a simple
cycle of length twice the envelope span minus both deficits.
All these cycles and paths are literal after lifting.

No cover survives among the 13 remaining progression profiles:
**3,032 visited states**. Positive controls validate a representative
three-contact cover on designated test contacts, not on every vertex;
the theorem runs always require the full route. Independent quartet
reconstruction controls include zero stems/arms and coincide exactly
with all six input distances. The proof tests no maximum graph order.

Consequently any generic exact-four two-pole must be
**nonprogression**. Its independent strict ears admit at most
two stabbing points (three independent deficits either yield
≥5 lengths or must all coincide, the excluded AP). In fact
the points may be chosen in **edge gaps** rather than vertices:
intervals with disjoint interiors, including intervals merely
touching at a vertex, still give independent replacements.
Greedily take the last gap before the minimal right endpoint.
This does not eliminate the remaining nonprogression chamber,
and is not a full conjecture result or Lean proof.
