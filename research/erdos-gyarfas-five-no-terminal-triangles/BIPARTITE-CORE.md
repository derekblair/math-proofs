# Rooted linkage and two disjoint odd cycles for a bipartite cut-side core

Let (N) be the order of a least unrestricted Erdős–Gyárfás
counterexample and (D=\{4,8,16,\dots\}). Let (H) be a connected
simple dyadic-free graph of order (h) with (2h\le N), exactly two
specified degree-two vertices (a,t), all other degrees at least three,
and nonadjacent portals (a,t). If (S) is its set of simple terminal
path lengths, assume ((S+2)\cap D=\varnothing). These hypotheses
hold for a nonadjacent side of a balanced cut vertex in
[Ducoffe–Dumitru, Theorem 2.3](https://arxiv.org/html/2609.28594v1).
The forbidden (+2) translate there is supplied by the two old
attachments to the cut vertex. Let (Q=H-\{a,t\}), and suppose
(Q) is bipartite.

Then all four distinct portal neighbors are cubic in (H), and
(Q) is 2-connected. **Every pairing of those four vertices is
realized by two vertex-disjoint paths in (Q).** In particular there
are vertex-disjoint odd cycles of (H), one through (a) and one
through (t). Odd-cycle packing and transversal number in (H)
are therefore both two. No exact-five hypothesis, agreement of dyadic
witness exponents, or same-copy spectral arithmetic is needed.

## Small bipartite repairs

For completeness, a non-singleton bipartite dyadic-free graph (J)
with total degree deficit (\sum_v(3-d_J(v))_+\le3) gives a
dyadic-free minimum-degree-three graph of order at most (2|J|-1).
A forest on at least two vertices has total deficit at least
(3|J|-2(|J|-1)=|J|+2\ge4), so (J) has a nonempty 2-core. Pruning
isolated vertices and leaves does not increase total deficit.
The remaining graph has at most three degree-two vertices. If
there are none, keep it; for one, double at the sole marked
vertex. Of two defects of the same color, join the two by an
edge, which creates only odd cycles. For two of opposite colors
use two copies, one fusion and one linking edge at corresponding
defects; any simple cycle not in a copy consists of two odd
terminal paths plus one edge, hence is odd. For three defects
first join a same-color pair, then double at the sole defect.
All graphs are simple because the copies are disjoint except
for the single specified shared vertex, and the same-color
edge was previously absent in the bipartite core.
Pruning and repair reduce or respect the stated order bound,
which is strictly below (N) whenever (|J|\le h).

The key trimming move is as follows. Suppose (C\subseteq V(Q))
has at least two vertices, and its ordinary points have ambient
degree at least three; assume no original low joint is in (C)
for this version. If its outer neighborhood has at most three
vertices, retain an outer neighbor only if it has at least two
neighbors in (C). Each retained neighbor has at most one unit
of deficit in the induced graph on (C) and all retained
neighbors. Each omitted neighbor costs at most one edge from
(C), hence at most one unit of deficit total. Thus the
result has total deficit ≤3, is non-singleton, and is impossible
by the strict size bound. This argument does not assume a
retained neighbor was cubic or that the resulting graph stays
connected, though the relevant applications can take (C)
connected.

## Connectivity and colors

Since (S+2) misses (D), terminal length two is absent: the
two portals have no common neighbor. Their neighbor sets are
distinct degree-at-least-three points of (H), and deleting
(a,t) costs at most one degree at each. Thus (Q) has
minimum degree two, all potential low points are among its
four distinct designated joints, and if any joint had degree
greater than three in (H), then (Q) would have at most
three low points. Such (Q) is excluded by the small repair;
hence all four joints have degree exactly two in (Q).
If (Q) were disconnected, choose a component with at most
two low joints (the total over all components is four).
That component has minimum degree two and is non-singleton,
so the same repair applies. Thus (Q) is connected.

If (v) were a cut vertex of (Q), choose a component of
(Q-v) containing at most two low joints. It cannot be
a singleton: its lone vertex would have ambient degree at most
one in simple (Q). Keep (v) if it has at least two neighbors
in the component, giving at most one additional deficit;
otherwise omit it and lose only one edge. The total deficit
is still at most three and the resulting smaller graph is
bipartite and dyadic-free, contradiction. Hence (Q) is
2-connected.

We use the [generic arm lemma](ARM.md): each
portal neighbor of (a) begins an actual dyadic (a)–(t)
path, and similarly at (t). In a bipartite (H-a), those
two paths give odd paths from the two neighbors of (a) to (t),
so they receive the same color. Adding (a) would then preserve
bipartiteness of (H), contrary to its mixed-double +1 test.
Hence (H-a) and (H-t) are both nonbipartite. Since (Q)
is connected and bipartite, adding one old portal without the
other yields a nonbipartite graph only if that added portal's
two neighbors have opposite colors in (Q). Both original
pairs are therefore color-opposite.

## Seymour obstruction, restoration, and packing

Fix any desired pairing of the four joints. The two-disjoint-paths
theorem of [Seymour](https://www.sciencedirect.com/science/article/pii/0012365X80901582),
in the explicit facial-bag form restated in
[Yu, Disjoint Paths in Graphs I, §2, (2.2)–(2.4)](https://yu.math.gatech.edu/Papers/obstruction.pdf),
says that absence of the prescribed two vertex-disjoint paths
gives a disk-planar torso. It is obtained by deleting pairwise
disjoint, mutually nonadjacent bags avoiding all four joints,
each with at most three neighbors, and filling each neighbor set
to a clique. The boundary joints occur in the crossing order of
the requested pairing; furthermore every three-neighbor clique
from a bag can be taken facial. The latter is part of Yu's
formulation (and follows by its absorption observation).

Every bag must be a singleton. If a bag has a component on
at least two vertices, this component contains no low joint
and has outer neighborhood contained in the bag's ≤3 neighbors,
contradicting the trimming move. If a bag consists of several
isolated points, each has ambient degree at least three and
therefore is adjacent to all three common outside neighbors.
Two such points and two of their common neighbors form C4.
Thus each nonempty bag has one point, necessarily an ordinary
cubic point with exactly three neighbors in the torso.

Two such neighbor triples meet at most once; otherwise
the two associated bag points and two shared neighbors give C4.
Also every filled triangle edge is artificial, since a common
neighbor in the bipartite (Q) puts all three neighbors in
the same color class. Thus the triples' facial triangles have
edge-disjoint boundaries and distinct facial interiors. Put the
corresponding cubic vertex back inside each face as a three-star,
then delete all fill edges. This is an actual plane embedding of
exactly (Q), not just an assertion that its contracted torso
is planar.

But (Q) cannot be planar. Write (q=|Q|,m=|E(Q)|).
Degree sum gives (2m\ge 3q-4). In a planar embedding of the
simple 2-connected graph (Q), face boundaries are cycles.
Its bipartiteness and absence of C4 make every face have
length at least six, so Euler's formula gives (2m\le 3q-6).
The bounds contradict. Thus the prescribed linkage exists.
As nothing depended on the chosen pairing, this holds for all
three pairings, with no assertion about their exact lengths.

For the original pairing, each linked path is odd by its
opposite-color endpoints; close each with its two-edge portal
cap. This gives vertex-disjoint odd cycles through separate
portals. Any odd cycle of (H) meets at least one old portal
as (Q) is bipartite, so packing and transversal number are
exactly two. In the actual balanced counterexample, one such
side gives at least three vertex-disjoint odd cycles (using the
other side's known odd cycle), and two bipartite remainders give
at least four. No inference of biconnectivity of the full
counterexample or elimination of all bipartite remainders is
made: this excludes the *no disjoint packing* subbranch.
