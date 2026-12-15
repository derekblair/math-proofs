# Euler presentations, dominating cycles, and sharp tour obstructions

This studies the claw-free residual cubic root from
[Esfandiari–Magnant–Salehi Nowbandegani–Shirdareh Haghighi](https://digitalcommons.georgiasouthern.edu/math-sci-facpubs/756/).
A ring on 3m leaves is partitioned into m triples; each triple has one
private center joined to its leaves. Contracting each star gives a
6-regular quotient Q whose distinguished Euler tour is the ring. An
edge-dominating cycle is a simple connected cycle meeting an endpoint
of each root edge. Sheehan's conjecture remains open: the main converse
below may **change** the prescribed Euler presentation and does not
settle existence in every presentation.

## 1. Exact projection and a converse over presentations

Given an edge-dominating root cycle D, let W be the subgraph of Q
formed by its used, distinctly labeled ring edges. Then W is connected,
spanning, and has positive even degrees. If a center is not on D, every
one of its feet is on D and all six corresponding ring half-edges are
used. If a center is on D, two feet use one ring edge and one spoke
each; the third foot uses either two ring edges or none. This gives the
complete local list:
- degrees 6, 4, 2 in W correspond to foot incidence profiles (2,2,2),
  (2,1,1), (1,1,0), up to order;
- profiles (2,2,0) or (2,0,0) are not legal substitutes for the last two;
- no edge of Q−W joins two zero feet, by edge domination.

On W the transition at a two-edge foot is preserved; at an activated
center the two mixed feet are joined. The resulting circuit is the
projection of D. Conversely, for a **fixed** presentation the profiles,
zero-foot condition, and the test that the induced W transitions form
one circuit are sufficient, by expanding these transitions. If counts
of quotient vertices of degree i in W are n_i, then
`|W| = m+n_4+2n_6`. Exactly n_6 centers are unvisited, n_2 feet
are absent, and n_4 centers are visited with all three of their feet
still present.

**Converse with a freely chosen Euler presentation.** For every
connected spanning positive even W in a connected loopless 6-regular
multigraph Q, there is an Euler tour of Q whose cubic root has an
edge-dominating cycle projecting to exactly W. Fix Euler transitions
of W and a balanced orientation of R=Q−W. At a vertex of R-degree 4,
pair the two incoming darts and separately the two outgoing darts;
designate its incoming pair. At R-degree 2 designate its only pair;
at R-degree 0 designate none. Every R circuit contains a designated
pair: any nondesignated pair is outgoing–outgoing, and no oriented
edge can link two such pairs. Choose one W pair at each vertex with
a designation. Replace that W pair and the designated R pair with
two mixed pairs. Do this at all designated vertices. With the two
choices of reconnection, distinct circuits always merge, whereas
for two pairs of a single circuit one choice preserves one circuit.
Inductively the W circuit and every R circuit already touched stay
in one common circuit; untouched circuits remain separate until
their first splice. Thus the final transitions give a single Euler
tour of Q. Projecting back through W reconstitutes the original W
transitions. The zero feet are exactly the outgoing–outgoing pairs,
so edge domination holds by the orientation rule.

Consequently the minimum possible number of used ring edges across
all presentations of Q is exactly the minimum size of a connected
spanning positive even subgraph of Q. For Q formed by doubling the
edges of a connected simple cubic H this is the graphic TSP optimum
of H: a shortest spanning closed walk never uses an edge three or
more times, since deleting two copies would retain its support and
even degrees. As a further consequence every connected loopless
6-regular Q has **some** Euler presentation with a nonplanted
dominating cycle covering every ring foot: remove any simple circuit
disjoint from a spanning tree (the cotree contains a circuit), and
apply the converse. In this case W has only degrees 4 and 6.
This is an existence theorem for chosen presentations, not all.

## 2. An infinite 6-edge-connected quotient family with a sharp lower bound

Take a prism B=C_t □ K_2, t≥3, and replace each vertex with a copy
of the Petersen graph with one vertex deleted. Attach the three old
incident edges to the three distinct ports which were neighbors of the
deleted vertex. Write p=2t for the number of patches and m=9p for
the resulting simple cubic graph H's order. Q is the edge-doubled H.

H is 3-edge-connected. The prism has minimum cut 3: a nonconstant
cycle layer contributes at least 2, both nonconstant layers at least
4, and one nonconstant layer opposite a constant one gives a rung.
The remaining nontrivial case has both layers constant and at least
three rungs. A cut splitting a patch internally contributes at least
2 internal edges, since the deleted vertex can be put on whichever
side makes at most one of its three spokes cross in the 3-edge-connected
Petersen graph. A supposed cut of H of size at most 2 therefore either
splits no patch, contradicting the prism cut bound, or splits exactly
one and has no crossing external edge. The prism minus one vertex is
connected, so all intact patches are then on the same side, and the
minority side of the split patch contains no port. That would give a
cut of the same size in the original Petersen graph, a contradiction.
Hence Q has mincut 6. In every Euler presentation the cubic root
has no edge cut of size at most three with both shores nonsingletons:
the ring contributes zero or two crosses. If zero, all leaves are
on one side and moving even one center requires its three spokes.
If two, at most one spoke crosses. Put each discrepant foot on its
center's side; this adds at most two to the ring cut. A nontrivial
cut of complete stars would violate Q's mincut. If the centers were
all on one side, at most one leaf can be opposite. In particular
these examples are cyclically 4-edge-connected, not small-cut roots.

**Tour lower bound.** A spanning positive even connected W in Q has
excess K=|W|−m, equivalently sum of local charges (deg_W(v)−2)/2.
Every patch by itself is either clean (no charge) or dirty. A clean
patch needs some doubled external edge. If there is none, parity
and spanning connectedness give exactly two singly used external
ports. All interior degrees are then two except the two degree-one
ports. Connectedness of W rules out any separate internal cycle,
so the patch supplies a Hamilton path between those ports. Adding
the deleted vertex makes a Hamilton cycle of the Petersen graph,
which is impossible. A doubled external edge of a clean patch has
a port with no used internal edges. Its opposite endpoint must be
charged, otherwise the doubled edge is an isolated component of W.

Each clean patch chooses one such supporting edge. Group choices
by the dirty patch at the other end. In any dirty patch with s such
choices, charge is at least s+1:
- s=0: this is the definition of dirty.
- s=1: if charge were only one, its supporting port would have
  degree four and every other vertex degree two. If neither other
  port has a single external edge, the internal component of the
  supporting port cannot reach the outside except at its clean
  isolated endpoint, contrary to connectedness. Parity then requires
  both other ports singly used. The internal patch would again be a
  spanning Hamilton path, impossible.
- s=2: both support ports are charged. The third port must provide
  a connection to the rest of W, so it uses its external edge.
  Parity forces two copies, and it must also be charged to join the
  inside of the patch to the outside. Thus the charge is at least three.
- s=3: impossible, since all three external neighbors in the used
  support edges would be clean isolated ports, with no connection
  to the rest of W.

Every clean patch contributes one assignment, so summing the charges
of dirty patches proves K≥p=m/9. This applies to every rooted
presentation: every dominating cycle must satisfy n_4+2n_6≥m/9.
In particular if all centers are visited, at least m/9 of them
retain all three feet. Hence no complete exchange that both visits
every center and drops one foot at every center is possible, even at
these connectivity levels. This does **not** refute the proposed
vertocycle statement for stable cycles or the three-mark statement.

**Sharpness.** Use a Hamilton cycle of the base prism. In each patch
let a,b be its two ports along that cycle and c the unused port.
Petersen−c has a Hamilton cycle (the three concrete certificates
are below); its deletion of the original removed vertex gives a
path from a to b covering all vertices of the patch except c. Add a
two-edge detour to c along one incident internal edge. The attachment
vertex is not a or b because the Petersen graph has no triangles.
This yields exactly one charge per patch and a connected spanning W
with all degrees 2 or 4. Apply Section 1 to construct a root attaining
m/9 unexchanged centers while using every center. Thus the bound is
sharp over presentations of each explicit quotient. The value
10m/9 is a graphic TSP value for this family, not a new general
approximation lower bound.

## Sources and reproducibility

[Fleischner's survey, Theorem 15 and Figure 5](https://www.sciencedirect.com/science/article/pii/S0012365X00000674/pdf)
contains the compatible-circuit projection for preserving all ring
feet in a specified Euler presentation. In contrast the converse
here designs a presentation for a prescribed spanning even subgraph
and permits the profile (1,1,0). The underlying graphic TSP context
is discussed by [subsequent work on subcubic graphic TSP](https://doi.org/10.1016/j.jctb.2022.09.002).
The research check also inspected [Liu–Liu–Ning's degree-17
preprint](https://arxiv.org/abs/2611.06985). No novelty/priority claim.

`node ring-tour-support.cjs` independently constructs eight tight
Petersen-prism presentations (54 to 288 stars), checks 1,144
rooted edge-connectivity flow instances in H, checks the literal
lift for 150 additional random quotient instances (including
degree-six states), and verifies 2,499 total transitions/splices.
`lean RingTourSupport.lean` kernel-checks Petersen non-Hamiltonicity,
its 511 canonical cuts, three deletion cycles, and the charge-sum
conclusion. The general projection, connectivity and charge lemmas
are written in this note, not end-to-end formalized.

## 3. A fixed-presentation gap already on one doubled K4

The dependence on the Euler tour is real even for a 6-edge-connected
quotient. For the two words
`013021230132` and `013201321203`, every pair of distinct labels occurs
as an unordered ring adjacency exactly twice. Both quotients are
therefore the same doubled K4, with graphic TSP optimum four.
The corresponding cubic roots have minimum numbers of ring edges
in a dominating cycle **four** and **six**, respectively. The latter
has seventeen cycles of cost six. This is a strict fixed-presentation
gap, not a lack of some alternate. The literal simple-cycle DFS and
the independent exact ring-mask census agree; Lean checks the low
costs via 4096 mask candidates and the degree, domination and
connectivity predicates.

