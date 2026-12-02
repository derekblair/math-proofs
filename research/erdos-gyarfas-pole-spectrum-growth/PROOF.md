# Finite-order bounds for sparse terminal spectra in literal two-poles

Let G be a finite simple minimum-order counterexample to Erdős–Gyárfás,
of order N. Let H be a **literal induced connected two-pole** in G of
order n with 2n≤N: its two marked portals have internal degree exactly
two, all other vertices have internal degree at least three, and
the only edges leaving H are incident to its two portals. Each portal
has at least one such external edge by the minimum degree of G.
This includes either literal pole in every disconnected exterior
pairing from the [disconnected exterior setup](../erdos-gyarfas-disconnected-exterior/PROOF.md).

Let D={4,8,16,…}. First assume H biconnected. Its actual terminal
path-length spectrum S has both parities: two fresh copies, one
identified seam and one edged seam, form a simple minimum-
degree-three graph of order 2n−1<N. Since there is just one fusion,
there are no parallel edges even if the old portals are adjacent
or share neighbors. Every nonlocal cycle consisting of paths in
both copies must cross both seams, giving a length in 2S+1. An
even dyadic cycle not inside one old copy therefore forces
opposite-parity terminal lengths. This applies also to a literal
block that is itself a two-pole. Set s=|S|≥2 and fix a longest
terminal path P of L edges. Define the positive deficits
Δ={L−a:a∈S,a<L}, and let e be the number of even members of Δ.
In general e≤s−2 by the parity conclusion.

The [previous exact-five result](../erdos-gyarfas-unmatched-127/STRUCTURE.md) additionally exploits old unmatched
offsets to exclude a five-term AP when 3n<N. We retain those sharper
constants only in that setting. The general (also articulated)
finite-order theorem needs neither those offsets nor 3n<N.

## 1. Every outside component yields a literal power ear

An outside component Q is a connected component of H−V(P).
It has at least two boundary edges by biconnectivity. If two
boundary edges share an inside endpoint, they have distinct
P endpoints by simplicity and form an actual two-edge ear.

Otherwise all inside boundary endpoints are distinct. If there
are k≥3 such edges, cap Q by connecting all k inside endpoints
to **one** fresh vertex z. Each endpoint loses only its
one boundary edge when separated from P and has it restored by
the cap; every other degree is unchanged. The fresh vertex has
degree k≥3, so the capped graph is simple with minimum degree
at least three, and order |Q|+1<N. A dyadic cycle guaranteed
by minimality cannot lie in Q; it uses z and **exactly two**
of its incident edges, no matter how high the degree of z is.
Replace those edges by the corresponding two literal boundary
edges. If the P endpoints coincide, this makes a dyadic simple
cycle in H (the internal path is wholly in Q), impossible.
Thus it gives an ear between distinct P vertices with the same
dyadic length.

If there are exactly two boundary edges, biconnectivity forces
distinct endpoints on both sides: a common inside endpoint
would separate the rest of Q, or Q would be a forbidden
degree-two singleton. A common P endpoint would separate Q.
The Q endpoint degrees are at least two. If either is at
least three, taking Q directly or doubling at the unique
degree-two vertex yields a smaller minimum-degree-three
dyadic-free graph. Hence both endpoint degrees in Q are
exactly two. Add a new two-edge path between them, then
double at its unique degree-two midpoint. This simple repair
has order 2|Q|+1<N (since |Q|≤n−2), and every cycle stays in one macro copy.
A required dyadic cycle consists of the new two-edge path and
an actual Q portal path. Its two boundary edges lift it to an
ear of that same length along P.

Consequently each Q yields a P-avoiding ear of positive
power-of-two length at least two. These ears from distinct
components have disjoint interior vertices. Any such ear
must strictly shorten its route segment: if longer, P was
not longest; if equal, their union is a forbidden simple
cycle of twice the ear length, including when the ear
length is two. Every chosen ear therefore has a deficit
in Δ. This generalizes the previous small-boundary proof:
there is no remaining exception for large, all-distinct
boundaries.

When k≥4 with distinct inside endpoints, one prescribed
boundary endpoint may be left unjoined to the cap; then
the cap still has degree≥3, and the sole possible defect
can be doubled at order ≤2|Q|+1<N. A power ear avoiding
that prescribed *boundary edge* must exist. This auxiliary
consequence is not needed for the bounds below.

## 2. At most s route contacts per outside component

Let p_0<…<p_(r−1) be the distinct P vertices incident
to the same Q, and fix one neighbor x_i in Q for each p_i.
Neighbors may repeat. Choose any spanning tree T of Q.
Its x_i–x_j path, plus the two boundary edges, is an actual
ear with distinct endpoints p_i,p_j; when x_i=x_j it
has length two. For i<j define its deficit

    d(i,j) = p_j−p_i−dist_T(x_i,x_j)−2 ∈ {0}∪Δ.

It is nonnegative by maximality of P. For every i<j<k
the tree triangle inequality yields

    d(i,k) ≥ d(i,j)+d(j,k)+2.

Hence d increases strictly on extending either endpoint,
and at the earliest attachment there are r−1 distinct
deficits. This always gives r≤s+1, without any parity
condition.

If r=s+1, every nested endpoint-extension chain from an
adjacent pair to the extreme pair has exactly s distinct
deficits and uses the whole ordered set {0}∪Δ. (Start
from that adjacent pair, extend one endpoint one contact
at a time until the extreme pair.) Thus every adjacent
pair has deficit zero. Tree-distance parity is additive
along triples, since it is the sum of endpoint bipartition
colors modulo two. Therefore d(i,k)≡d(i,j)+d(j,k) mod 2,
so all deficits are even, by adding the adjacent ones.
But the chain from the earliest contact realizes every
possible deficit, including an odd one because S has
both parities. Contradiction. Hence r≤s.

## 3. Bounding the length of P

Any k strict ears with pairwise disjoint intervals on P
and pairwise disjoint interior vertices produce at least
k+1 distinct terminal lengths: use a nested chain of
subsets, and the positive deficits strictly increase.
Thus any family whose internal vertices are disjoint can
be stabbed by at most p=s−1 points of P, via the greedy
minimum-right-endpoint rule on closed intervals.

For the unmatched exact-five case with 3n<N, we may set p=3 rather than
4. Four pairwise disjoint strict ears would yield at
least six distinct deficits if any two individual ones
differ (use 0, the two, their sum, then the two remaining
to increase the maximum). If all four equal they would
give a five-term AP, which was already excluded under
3n<N. This is the only use of the relative size condition.

For chords, each span minus one belongs to Δ, so there
are at most s−1 spans. Group chords of fixed span d at
one stabbing point. Starts i<j differ by f≤d. If f=1
the chords and their two parallel path edges make C4.
Otherwise the crossing/backtracking terminal route
has the positive even deficit 2f−2 (when f=d the backward
piece is empty). Fixing the earliest start, each later
start gives a distinct even deficit. Consequently there
are ≤e+1 chords per group, so ≤p(s−1)(e+1) chords total.

For the chosen power ears from all outside components,
group by stabbing point and equal deficit δ∈Δ. Two
intervals in such a group cannot nest, including equal
intervals: the two ears and the two leftover route
arcs give a simple cycle of length twice the outer ear's
power-of-two length. Zero-length connector
arcs at shared endpoints are allowed. Fix the earliest
interval [a,b]. Each later [c,d] therefore has
a<c≤b<d. Following the first ear, backwards from b to c,
and the second ear gives a simple terminal route of
deficit 2δ−2(b−c) in {0}∪Δ_even. The later starts c
are distinct, so there are at most 1+e later ears and
at most 2+e total per group. Consequently the *total*
number of outside components is ≤p(s−1)(e+2).

Every route vertex, including its degree-two terminals,
needs at least one incidence outside the backbone edges.
Count two per chord and distinct P contact vertices
per component (not the number of contact edges). It
follows that

    L+1 ≤ p(s−1) [2(e+1)+s(e+2)].

Without a relative size condition, take p=s−1 and e≤s−2:

    L+1 ≤ (s−1)^2(s²+2s−2) < s⁴.

For unmatched exact-five and 3n<N, p=3 and e≤3 give L+1≤396.
If L is odd, the +0 and +2 mandatory hits require two
distinct even lengths (no two powers in D differ by
two), so e≤2 and L+1≤312. Thus the edge bounds are
L≤395, or L≤311 in that odd subcase.

## 4. From bounded terminal length to bounded pole order

First H cannot be pruned to a proper induced subgraph
retaining both portals with degree ≥2 and all others
with degree ≥3. If it could, delete those same vertices
of H from the original G, keeping every original edge
leaving H. Such edges are only at the two retained portals
and restore their degrees to at least three,
while every external vertex is unaffected. The result
is an induced graph of strictly smaller order, still
of minimum degree at least three and dyadic-free.
This would contradict minimality. This argument uses
no assumption about edge minimality or 2n−2 edges.

Let c be the circumference of H and ℓ its longest
unrestricted path length in edges. To link the terminals
to a cycle C, use two vertex-disjoint arms to distinct
cycle vertices: if neither terminal is on C, set-to-set
Menger gives the arms since deleting one vertex cannot
separate {s,t} from C, and truncate at the first C
vertices. If both terminals lie on C, use the two
zero-length arms. If exactly one lies on C, use its
zero-length arm and connect the other terminal to the
remaining cycle in H−(that terminal on C), truncating
at first contact. Joining the arms by the longer
cycle arc gives a simple terminal path of length at
least |C|/2. Hence c≤2L. By [Nikoghosyan, Relative
Lengths of Paths and Cycles in 2-Connected Graphs,
Corollary 1 (2019)](https://arar.sci.am/Content/261494/14-20.pdf),
c≥2√ℓ, with both lengths measured in **edges**. Thus ℓ≤L².

Run ordinary undirected DFS of H rooted at one portal.
All graph edges are between ancestors and descendants.
At a DFS vertex v, let d be the number of vertices on
its root-to-v tree path, including both ends. A child
subtree can have neighbors outside itself only on this
retained path; distinct child subtrees have no edges
between them. Keep the child subtree containing the
other terminal, if any. For each ancestor including v,
keep just enough additional child subtrees to preserve
its internal degree threshold (two for a portal,
three otherwise). For d≥2, the retained spine already
supplies one neighbor at its root, two at interior
ancestors, and one at v. Thus at most
1+(d−2)+2=d+1 additional subtrees can supply all
missing neighbors. Accounting for the reserved other
portal gives at most d+2 retained children. The d=1
case similarly needs at most two child subtrees for
the root's degree and one for the other portal.
If v had more than d+2 children, discarding all the
unneeded subtrees is a forbidden induced pruning:
vertices outside the spine lose no neighbors, and the
spine degrees were protected. Therefore branching is
at most d+2.

DFS depth in edges is at most ℓ≤L², and at depth j
there are at most 3·4···(j+2)=(j+2)!/2 vertices.
Consequently

    n ≤ (1/2) Σ_{j=0}^{L²} (j+2)!.

For integer s≥2 put

    F(s)=(s−1)²(s²+2s−2)−1,
    B(s)=(1/2) Σ_{j=0}^{F(s)²} (j+2)!.

Then n≤B(s) for a biconnected pole. In particular the
biconnected exact-five pole itself has absolute finite order.
In the unmatched case with 3n<N use L≤395 or 311 instead.

## 5. Articulated poles and general order growth

If H has a cut vertex, its block-cut tree is a path between
two end blocks containing the two different portals away
from all cut vertices. Here is the minimality argument.
A leaf block is not a bridge, since its non-cut endpoint
would have degree one in H. A nonbridge leaf block with
no portal other than its cut vertex has min degree at
least three except possibly at that cut vertex, whose
block degree is at least two. It is already a smaller
counterexample or becomes one by doubling at its sole
defect, at order ≤2n−1<N. Thus every leaf block contains
one of the two actual portals away from its cut vertex;
there can only be two leaves and the block-cut tree is
a path. In every nonbridge block the two relevant
ports are its two adjacent cuts, or one cut and original
portal in an end block. All other degrees are at least
three internally. If either port exceeded degree two
internally, the same direct/one-defect repair would
give a smaller counterexample. Both therefore have
internal degree exactly two. The block is induced, as
an omitted edge within a block would belong to the same
block. Nothing leaves this block at a nonport in H or
G; each of its marked ports has at least one outside
neighbor (in adjacent blocks or outside H). Thus each
nonbridge block independently satisfies the hypotheses
of the biconnected literal-pole theorem above.

Write t for the number of these blocks, h_i for their
orders, T_i for their terminal spectra, and b for the
number of bridges in the chain. Each actual overall
portal path traverses one portal path in every block
independently, and uses every bridge; thus
S=T_1+…+T_t+b. Every T_i has both parities from the
2h_i−1 repair, so |T_i|≥2. The elementary sumset bound
|A+B|≥|A|+|B|−1 follows by the increasing sums along a
monotone grid path. Therefore t≤s−1 and |T_i|≤s (hold
the other summands fixed). No two bridge blocks are
consecutive, as their common nonterminal cut vertex
would have degree two in H. Thus b≤t−1, and counting
each shared cut once gives
n=Σ_i h_i+b−t+1≤Σ_i h_i. Since B is increasing,

    n ≤ (s−1) B(s)

holds for every literal two-pole in the stated regime,
including articulated H. In particular a fixed
terminal-spectrum cardinality permits only finitely
many possible orders. As F(s)<s⁴, this bound gives
log n=O(s⁸ log s) and hence
s=Ω((log n / log log n)^(1/8)) as n grows.

Bounding the order or spectrum cardinality of one
pole alone gives **no bound on its partner or on
the global N**. This finite-order reduction is
enormous and does not enumerate the remaining
graphs, exclude exactly five all-order, find a
counterexample, or claim a Lean formalization.
