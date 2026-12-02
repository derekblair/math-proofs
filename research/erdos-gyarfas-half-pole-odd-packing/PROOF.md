# Odd-cycle packing reduction in a half-size Erdős–Gyárfás pole

Let D={4,8,16,...}. Assume N is the order of a least-order simple graph
of minimum degree at least three with no D-cycle. A half-size pole H
is connected, simple, has no D-cycle, has two exact degree-two vertices
a,t, and every other vertex has degree at least three; 2|H|≤N. Statements
below are necessary conditions, not an exclusion of all such poles.

Use two preceding repair facts:

* A graph on at most |H| vertices, minimum degree two, and at most one
  degree-two vertex cannot be dyadic-free: if there is a defect, identify
  it across two disjoint copies. The degree at that vertex becomes four,
  and simple cycles stay within a copy. The new order is strictly <N.
* The earlier bipartite three-defect repair excludes any nonempty
  bipartite dyadic-free graph on at most |H| vertices of minimum degree
  two and total deficit at most three (counting sum max(0,3−degree)).
  For a connected graph on at least two vertices with deficit ≤3 the
  same exclusion holds: a forest on n≥2 vertices has deficit at least
  n+2≥4, so the 2-core is nonempty. Deleting degree-zero or degree-one
  vertices never increases total deficit. We use only this form of the
  previously established repair.

## A. Odd cycles in every nonbridge block, simultaneously

In a nontrivial block-cut tree every leaf block is nonbridge (a leaf
bridge would have a private degree-one vertex). Every leaf block contains
a private portal, since otherwise only its cut vertex could be a defect
and its internal degree is at least two, contradicting the first repair.
There are therefore exactly two leaves and the tree is a path; the two
portals are private to distinct end blocks. Every nonbridge block has
two distinct prescribed sockets (a neighboring cut vertex or a private
pole portal). All its other vertices have degree at least three in the
block, and both sockets have degree exactly two by the first repair.
A biconnected H itself is treated as one block, with its two portals as
sockets.

For every nonbridge block B and either socket x, B−x is connected, has
at least two vertices, and total deficit at most three: at most one old
unit at the other socket plus at most two lost incidences. This counts an
adjacent other socket (dropping to degree one) correctly. It follows
by the second repair that B−x is not bipartite. Choose an odd cycle
in each block avoiding the right-hand socket, orienting the chain from
one private portal to the other. Distinct blocks only intersect in a
shared cut vertex; whenever two chosen blocks share one, the cycle in
the left block avoids it. Thus H has at least as many vertex-disjoint
odd cycles as it has nonbridge blocks. In particular, any half-size
pole with no two disjoint odd cycles must itself be biconnected. No
terminal-spectrum condition was used.

## B. Normalize the signed graph before invoking Slilaty

For the rest assume the two portals are nonadjacent and have no common
neighbor. Both follow in the nonadjacent S+2-miss chamber, with S the
terminal path spectrum. Assume also that H has no two disjoint odd
cycles. By A it is biconnected. Delete each degree-two portal and replace
its incident two-edge path by one positive link joining its distinct
neighbors; sign all the other links negative. Call this signed
multigraph J. The two positive links have disjoint endpoints. The only
possible parallel pairs have opposite signs (if a portal was in a
triangle); there are no loops. Suppression preserves biconnectivity:
paths avoiding a prescribed surviving vertex can be suppressed in
H minus that vertex. It preserves cycle signs after expansion and
vertex-disjointness in both directions; in particular a two-edge
opposite-sign parallel cycle expands to a triangle. It also preserves
whether deletion of any prescribed ordinary vertex balances the graph.
J is unbalanced by A. If J has a balancing vertex, we obtain an ordinary
one-vertex odd-cycle transversal of H. Otherwise J is tangled.

Apply Slilaty, *Projective-planar signed graphs and tangled signed
graphs*, Theorem 1.2, to connected tangled J. Its alternatives are
orientation-compatible signed projective planarity, the switched
−K5 with possible positive loops/same-sign parallels, or a t-sum
(t=1,2,3) of a tangled part and a balanced part, where the balanced
summand has ≥2,≥3,≥5 vertices respectively. A t-sum deletes its shared
balanced clique after identification; all remaining links originate
in one summand or the other.

The projective embedding would extend to the all-negative H: subdivide
each positive link through its suppressed portal into two negative
links (the sign of each closed cycle is unchanged). This contradicts
the sphere-lift Euler proof in the companion topology note. The bare
−K5 alternative cannot have our opposite parallel pairs, and in the
remaining simple case the positive links are a matching: a triangle
through a positive link therefore has positive sign, unlike every
triangle of switched −K5. A 1-sum is impossible, because both summands
have interior vertices (the tangled part cannot consist only of the
seam, with our real graph loopless) and J has no cut vertex.

## C. Genuine portal-bearing, nonplanar pockets in 2- and 3-sums

Let Z be the t common seam vertices. Expand real positive links in the
balanced summand back through their original portal, but do not expand
or restore the deleted shared clique. Denote the resulting ordinary
bipartite graph B. Its cycles expand exactly to all-negative cycles, so
balance means bipartiteness. Let W be a component after deleting Z.
It has no incident real edges of H beyond Z. An expanded portal with
two seam neighbors is a possible singleton W; an interior ordinary
vertex has all its H incident edges present.

For a component W, keep each seam vertex having at least two edges
to W, include all its W edges, omit other seam vertices, and do not
add seam-seam edges. This subgraph of H stays bipartite if W is on
the balanced side. Its deficit is at most t+p, where p is the number
of original portals in W: a kept seam vertex costs at most one and
an omitted seam vertex costs at most one lost incidence in W. It is
connected. Consequently a component of order ≥2 is impossible on this
side when t+p≤3. A portal-free ordinary singleton has at least three
distinct real seam neighbors.

* For t=2, a balanced interior contains at least one ordinary vertex
  by the size requirement of Theorem 1.2. Its component cannot be a
  portal-free singleton (only two seam neighbors); if it contains one
  or zero ports, the preceding exclusion applies. Thus a single
  component of B−Z contains both portals and all interior ordinary
  vertices. It has order at least three, and its trimmed graph
  has deficit ≤4. Its nonempty 2-core is nonplanar by the Euler check
  below. In particular neither portal can be a seam-only expansion.
* For t=3, a balanced interior contains at least two ordinary vertices.
  A nontrivial portal-free component is impossible. At most one
  ordinary portal-free singleton can occur: two each attach to all
  three seams, giving a literal 4-cycle. Thus at least one component
  contains both an ordinary vertex and a portal.

  If a portal-bearing ordinary component's trimmed graph has a nonempty
  2-core, this core is nonplanar by Euler (deficit ≤5). Otherwise
  the trimmed graph is a tree: it is connected and has order at
  most t+p−2, by the forest deficit bound. For p=2 the resulting
  order bound is three, impossible for a connected component with
  both portals and an ordinary vertex: the portals are not adjacent
  and have no common neighbor. For p=1 the order bound is two, so the
  retained graph consists only of an ordinary u and its portal x,
  with no retained seam. The vertex u has at least two direct seam
  links and x has one; no seam was retained and t=3, so exactly these
  three links reach distinct seams. The bipartition of B assigns the
  two direct neighbors the same color and the third the opposite
  color. Call this the two-vertex twig case.

  If every portal-bearing ordinary component were such a twig,
  at least two ordinary interior vertices require two twigs, or
  a twig plus one ordinary singleton. The latter creates a 4-cycle
  because the singleton sees both direct seam neighbors of the twig
  hub. Two twigs with the same direct pair also create a 4-cycle;
  with different direct pairs their two color requirements contradict
  each other. Thus some portal-bearing ordinary component has the
  required nonplanar 2-core.

**Euler check.** A nonempty connected bipartite C4-free planar graph
of min degree ≥2 satisfies 2m≤3n−6 by facial walks of length ≥6
(the min-degree condition prevents immediate facial reversals).
Degree deficit ≤5 instead gives 2m≥3n−5. A nonempty 2-core could
be disconnected; take any component and use the same deficit bound.

**2-sum complement.** In the surviving 2-sum, the complementary
tangled side still has ordinary interior vertices. Otherwise it would
have only two seams, and could be unbalanced only by a negative loop
or opposite-sign parallel pair. There is no loop; all real positive
links have their portals on the balanced interior, so the only
possible positive link on this side would be the added shared clique
edge. If both signs occurred between the two seam vertices of this
summand, either one of those vertices would be balancing in this
two-vertex summand, contradicting its tangling. Each complementary
component attaches to both seams by biconnectivity, has at least two
vertices, and must be nonbipartite by the preceding trim/test (deficit
≤2). Thus there is exactly one complementary component, or we'd
get two disjoint odd cycles immediately. Each seam sends at most
two real links to it: retaining a seam with ≥3 such links, and
retaining the other only if it has ≥2 links, gives all degrees at
least two with at most one degree-two defect; if the other seam has
one link, omitting it loses exactly one incidence. The first repair
then contradicts minimality. The actual two-defect nonbipartite
complement is **not** excluded by bipartite repair.

## Residual

For the stated nonadjacent, no-common-neighbor half-size class, either
there are two vertex-disjoint odd cycles, an ordinary balancing vertex,
or a real 2-/3-separation exposing a portal-bearing nonplanar balanced
pocket as specified above. This is not a proof of two disjoint odd cycles
in the two residual alternatives, nor an exclusion of balanced cut sides.

Primary source: Daniel Slilaty, *Projective-planar signed graphs and
tangled signed graphs*, J. Combin. Theory Ser. B 97 (2007), Theorem 1.2
and the t-sum definition immediately before Theorem 1.1.
https://corescholar.libraries.wright.edu/math/320/
https://www.sciencedirect.com/science/article/pii/S0095895606001432
Author manuscript text:
https://www.academia.edu/390665/Projective_Planar_Signed_Graphs_and_Tangled_Signed_Graphs
