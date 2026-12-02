# Three-low comparison for asymmetric OCT1, and its finite-prefix limit

Write D={4,8,16,...}. Let N be the least order of an unrestricted simple
graph of minimum degree at least three with no D-cycle, if one exists.
Consider a balanced articulation side H of order h, N=2h+1, with
nonadjacent degree-two portals a,t and all other vertices cubic. Use
the cubic OCT1 normalization: after deleting one ordinary balancing
vertex, the minority edge zw is unique relative to the resulting
coloring; deleting zw makes R bipartite with a,t in one color and
z,w in the other. The previous cubic degree argument excludes an edge
zw incident to either portal, so the four roots are distinct.

Let B consist of R and the original cap c adjacent to a,t. The low
vertices of B are precisely c,z,w, are distinct, and are in one color.
The graph is bipartite (put c in the color opposite a,t), and D-free
as a subgraph of the original articulation block. The comparisons
below need only this three-low bipartite B, not cubicity away from the
three lows. Put b=|B|. For the single-graph comparisons it suffices
that 2b−2≤N and b≥4; the two-copy comparison requires 2b−2<N.
The actual balanced case has b=h+1 and N=2b−1.

## Exact comparisons

Fix two distinct lows p,q and let r be the third; put U_pq for their
simple path-length spectrum.

* **A D−2 path avoiding r.** Add the edges rp,rq. They were absent
  because all three endpoints have the same bipartite color. The
  new graph has minimum degree at least three and order b<N.
  A D-cycle must use both inserted monochromatic edges: using
  precisely one makes the cycle odd, and using neither stays in B.
  Cutting the two-edge r-cap gives a simple p–q path in B of length
  D−2 avoiding r.
* **A D path through r.** Suppress r by replacing its two incident
  edges with an edge between its distinct neighbors. This edge
  is new and monochromatic. Also add the absent monochromatic
  edge pq. These two new edges have disjoint endpoints (opposite
  colors of the original bipartition); all degrees are now ≥3 and
  order is b−1. An even forced dyadic cycle uses both. Cut at pq
  and expand the suppressed link through r: the shifts −1,+1 cancel.
* **A D path avoiding r.** Identify p,q and discard duplicate
  edges. These endpoints are same-colored and have at most one
  common neighbor (no C4), so the merged degree is ≥3 and a
  common neighbor loses at most one. Suppress r as above; its two
  neighbors are in the opposite color and remain distinct after
  the identification. Thus the unique possible degree-two defect
  is the old common neighbor. If necessary identify the defect
  between two disjoint copies of the repaired graph. This preserves
  simplicity, fixes degree, and creates no additional simple cycles
  across copies, at order at most 2(b−2)−1<N. A D-cycle stays
  clear of the sole new monochromatic shortcut. It must switch
  preimages at the p,q weld, or it lifts to an old cycle in B−r.
  Splitting there gives the claimed simple D-path avoiding r.
  A duplicated common-neighbor edge allows either preimage; a
  cycle using it can be lifted to an old cycle, so does not affect
  the conclusion.
* **Every pair-spectrum cross sum hits D.** In two disjoint copies
  of B, choose arbitrary lows p,q in the first and p',q' in the
  second, and weld p to p' and q to q'. Join the two remaining
  lows by a simple edge. The two welds make degree four, and the
  remaining edge repairs both other degrees. The result is simple:
  within either copy the marked same-color pair was nonadjacent,
  so the welds do not duplicate an edge between them. Its order
  is 2b−2<N. A cycle that leaves one copy switches exactly twice,
  since the only three available switches are the two welded
  vertices and the new edge and a simple cycle switches evenly.
  The two interior pieces have even lengths by root colors.
  Consequently the edge cannot be a switch for a dyadic cycle.
  A forced D-cycle therefore gives an element of U_pq+U_p'q'.
  This holds for each of the nine ordered pair choices, including
  self comparisons.

All witnesses can use different dyadic powers. The shared odd
terminal spectrum of H=R+zw and H*=R+at is precisely
the lengths of z–w paths in B through c, minus one: remove the two
c-edges from that path and reconnect the z,w ends by their edge,
or reverse the operation. Their distinct even spectra are the
a–t and z–w spectra of R. In particular the z,w through-c D
witness already gives the old S_H+1 hit, but the D−2 avoidance
and the other rooted obligations remain meaningful.

For the separator argument, an elementary repair suffices for a
bipartite graph of minimum degree two with at most three degree-two
vertices. For one low, identify the lows of two disjoint copies;
cycles never mix across the unique identified point. For two lows of
different colors, suppress one (creating a single monochromatic edge)
and apply the same two-copy weld to the other; an even cycle cannot
use the single monochromatic edge. For two or three lows with a
same-color pair, add the absent edge between that pair; this too
cannot create an even cycle. If a third low remains, use the one-low
weld. No repair uses more than twice the order minus one (and zero
defects need no repair). If a connected fragment with two or more
vertices only has total positive shortfall at most three, it is not
a tree: the sum of three minus degree on a tree is its order plus
two. Removing a leaf cannot increase total positive shortfall, so
pass to its nonempty 2-core first.

There is also a minimal-host connectivity consequence: any
2-cut of B only isolates one degree-two root. Indeed, every
nontrivial component W after deleting its two seam vertices must
contain at least two lows. Otherwise keep each seam with
≥2 edges to W and omit the rest, incurring at most two added
deficit units; the preceding bipartite ≤3-defect repair
gives a smaller graph of order ≤2b−1, and strictly smaller since
W and retained seams are a proper subset. The untrimmed W is
non-singleton; if necessary prune it to its nonempty 2-core,
as a forest of at least two vertices has deficit at least four.
Before this argument, B is connected in its application and
2-connected by the same one-seam argument: choose a component
with at most one low when a seam is deleted; a singleton is
impossible by minimum degree two. Only three lows exist, so a
2-cut cannot yield two nontrivial components. Every singleton
must be a low with both seams as neighbors, and two such
singletons would make C4.

## Literal obstruction to a fixed-prefix inference from the spectra

**Theorem (finite-prefix scope).** For every cutoff L≥512 there
exists a finite simple graph of minimum degree three with a cut
vertex and two isomorphic cubic OCT1 sides of equal order. It has
no dyadic cycle of length ≤L. On either side, all the comparison
hits above hold already at powers ≤512. All old original-portal
arm hits, the self and mixed H/H* 0/1/2 two-pole comparisons, and
all three-seam exchange permutations between the four H/H*
deletion types hold at powers ≤512 as well. The original and
swapped terminal even spectra differ (the swap has a +2 hit)
while their odd spectra agree. Its B has no nontrivial 2-cut.
This is not a counterexample to Erdős–Gyárfás or to an argument
using the full least-order hypotheses or arbitrarily large powers.

**Finite active graph.** The file augmented.json gives an integer
weighted cube with two extra ears, marking roots c=8,z=9,w=10
and neighbors a=11,t=12 of c. Expand each entry [u,v,length]
to a literal path of that many unit edges, introducing fresh,
mutually distinct interior vertices. Both F and F−c are
biconnected, all vertices have degree 2 or 3, and a,t have
degree three already. F is bipartite with c,z,w same-colored.
All 78 distinct literal cycle lengths (range 48 to 396) miss D.
The independent verifier uses the expanded graph, not the
weighted search program, to enumerate ordinary simple paths and
cycles. This computes every displayed comparison, not just
unchecked arithmetic. The arm hits for both portals are 64 and
256. The largest witness among all tested comparisons is 512;
the same-colour two-copy matrices need at most 128. No
terminal/through/avoidance test consults completion padding. A separate positive
normalization control literally materializes a 2,239-vertex B from
139 Heawood-minus-vertex patches, verifies both OCT1 poles and their
color/degree constraints, and detects a C8 in the cheap padding.
That graph is not the large-prefix witness.

**Degree completion retaining local spectra and the 2-cut condition.**
The verifier finds 204 open degree units in one color and 213 in
the other (not counting the three designated degree-two roots).
Each open vertex needs exactly one unit. Group each color's units
in triples using the pinned triples.txt; call each triple's
three new incidences to a virtual apex the *legs*. In the
virtual graph, all nonroots have degree three. The exact
cutcheck enumerates all 488,566 one/two faults, each a vertex
deletion or a leg deletion. It finds one nontrivial component
and no other component except the three single-root exceptions
when precisely both its neighbors are deleted.

For each triple, replace its virtual apex by a disjoint copy of
X−v where X is a finite connected cubic bipartite 3-connected
graph of girth >L+2, and v is any vertex. Attach the three old
legs separately to the three distinct old neighbors of v;
choose orientation of the bipartite colors to agree. This
raises all nonroot degrees to three and keeps the three roots
degree two. The completion is simple and bipartite. A
simple path between active vertices, or a cycle meeting a leg,
traverses a patch between two different legs; that patch
traversal alone has length at least girth(X) when the two
attachment edges are counted. Indeed an internal path between
two port neighbors closes via v with two edges back in X.
A cycle inside a patch also has length at least girth(X).
Thus the actual completed graph keeps exactly the active
graph's lengths up to L for all the tested short paths, even
after designated portal deletions. Its root neighbors for those
deletions were already all active, since a,t were cubic and
c,z,w don't receive legs.

The virtual fault test transfers to the completion. If no more
than one deleted vertex is inside any given patch, the surviving
patch is connected (X minus v and at most one vertex); it loses
at most one leg due to an internal deletion, and may lose
other legs due to a deleted outer anchor. Thus a fault is
faithfully dominated by a virtual leg deletion, or represented
by the same outer vertex deletion. If both deletions are inside
one patch, the outer graph with that virtual apex deleted is
connected. Every surviving component of the patch contains a
surviving leg port because X minus the two deleted vertices
was connected through v. Each patch fragment reconnects to
the outer graph. This proves the stated 2-cut test for B.
It also proves B−c is biconnected: a singleton z or w after
deleting c and one further vertex cannot have both neighbors
deleted, since neither z nor w is adjacent to the same-colored
c. None of these steps needs a hypothetical counterexample.

For completeness construct arbitrarily high-girth X as follows.
Take the finite ball of all reduced words of length ≤m in three
involutions. For each of the three letters pair a word with its
left-multiple by that letter when both stay in the ball; fix
remaining boundary words. These are permutations of order two.
No nonempty reduced word of length ≤m gives the identity
permutation, by acting on the empty word and seeing each prefix
stay in the ball (or reversing multiplication order). Generate
a finite group by pairing each of the three permutations with
1 in the cyclic group of order two, then take its Cayley graph
on these three involutions. This is simple, connected, cubic,
bipartite by the added coordinate, and has girth >m: a simple
cycle spells a nonempty reduced relator. Permuting the three
letters on the word ball conjugates their permutations and
permutes the generators, so the Cayley graph is also
edge-transitive. Watkins' vertex-connectivity theorem for finite
connected edge-transitive graphs implies 3-connectivity; use
m>L+2. Thus the padding has an explicit finite description for
every requested cutoff without materializing its enormous order.

Now take the completed B, remove c to form R, and add the
same-color edge zw to obtain H. It is biconnected, cubic
except exactly the two degree-two portals a,t, and OCT1.
The cap block H+c is B+zw; any cycle using zw alone in the
bipartite coloring is odd. Therefore the capped block misses
dyadic cycles up to L. Glue two copies at c to obtain the
claimed graph of minimum degree three: simple cycles cannot
leave one copy through the sole shared vertex and return
through it again. The same argument gives dyadic avoidance
up to L for H* (add the other monochromatic edge at instead).
All prescribed rooted positive and negative conditions are
literal up to L.

**Limits.** The assembled graph is not claimed to be minimum
order for any finite-prefix problem. The padding introduces
genuine ordinary 3-separations, which may be ruled out in a
least-order graph by separate bipartite repairs. The control
does not impose Ducoffe–Dumitru's edge-specific odd-cycle
witness for every padded edge at these low powers, nor the
exact-five hypothesis. It obstructs deducing a contradiction
from the stated path/sum/seam constraints and cycle absence
within the same fixed prefix, even when full-degree realizability
and the three-low 2-cut constraint are enforced. It does not
preclude a proof using other constraints, full minimality, or
powers that grow with the host order.

Sources: Ducoffe–Dumitru, Theorem 2.3 (articulation structure)
and Lemma 2.1 (separate edge witness)
https://arxiv.org/html/2609.28594v1#S2 .
Watkins, *Connectivity of transitive graphs*, JCT 8 (1970),
23–29, https://doi.org/10.1016/S0021-9800(70)80005-9 .
The edge-transitive connectivity result is also explicitly
attributed to Watkins in the abstract of Imrich's primary
*On the connectivity of Cayley graphs*, JCT B 26 (1979),
323–326, https://doi.org/10.1016/0095-8956(79)90007-8 .
