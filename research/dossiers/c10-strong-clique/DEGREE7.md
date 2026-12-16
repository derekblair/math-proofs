# Degree cap seven: exact C10-free strong-clique maximum 34

The [Lean theorem](../../../lean/MathProofs/C10StrongClique.lean)
`C10Profile.exact_seven` proves the sharp bound. Its proof uses
[the five-pair argument](../../../lean/MathProofs/C10StrongClique/Six/Main.lean)
and separate kernel-checked certificates for six and seven pairs.
The paper reduction and external replay below describe the original
research argument. No priority claim.

## Attainment

Take K7,4, choose two vertices on the side of size seven, and attach three
spokes to each. Put all nine edges between the two sets of new endpoints
in the ambient graph but leave those nine edges unselected. All other
34 edges are selected. The graph has 17 vertices and maximum degree
seven. The argument for the cap-six witness applies: the bipartite core
and the exterior gadget have no cycle of length ten, and a cycle using
both is odd. A direct cycle and edge-pair replay is included.

## Six and seven matched edges

Take a maximum matching in the selected edges H. A matching-pair
scaffold consists of the matched edges and one ambient bridge between
every two of them. No scaffold of size eight fits cap seven; the size-six
and size-seven banks have 236 and 41 scaffolds. Their C10-free ambient
completions respecting the cap number 106,706 and 143. Isomorphisms used
for deduplication preserve the specified pairs; color fingerprints
partition candidates but never replace the actual isomorphism check.

A retained exterior vertex needs a nonempty contact mask on the matched
support, of size at most seven and using available degree slots. It
cannot touch both ends of an eight-edge simple path in the support.
A port of the mask is usable if its spoke is strong to every matched
pair. The number of selected inside edges is at most the clique number
of the graph of all eligible inside edges, adjacent when strong.
For an upper bound on exterior spokes take the better of two relaxations:

- A pair can use only one port, or use both at a common exterior
  vertex and have no other selected spokes. Otherwise replacing that
  matched edge by two spokes augments the matching.
- Pack admitted masks with repetition against the available degree slots.
  Give each mask the benefit of *all* its usable ports. This ignores all
  outside interference and only overestimates the maximum.

All size-seven supports and all but one size-six support give at most
34. The exception is the ambient K6 on one vertex of each pair, with
all six matched private leaves and no other support edges.

### The hairy K6 exception

An outside vertex selecting a spoke to a matched leaf must contact one
vertex from every matched pair: its selected leaf has no ambient
support neighbor in any other pair. Such a leaf carrier x is adjacent
to the leaf at each index in a nonempty set Lx, and to the core at each
index not in Lx. Extra contacts and outside edges can only help form
a cycle. For two carriers x,y with at least two indices in their union:

- If both leaf sets have size at least two and the union has at least
  four elements, choose disjoint pairs from the two sets. Each gives a
  length-four path between cores through its carrier and two leaves.
  Two core edges close a C10.
- If one can choose a leaf pair from one set and a third leaf index
  from the other set, use one length-four path through the first
  carrier and one length-three path from the third leaf's core through
  the second carrier to a fourth core. The latter core is available
  outside the union when both sets have size at least two and the
  union has size at most three. A singleton carrier sees every core
  except its leaf index, so a fourth core also exists in that case.
  Core connectors of lengths one and two close a C10.
- In the remaining case the union has size two. Choose distinct leaf
  indices, one per carrier, and two distinct core indices outside the
  union. Use two length-three paths, then two length-two core
  connectors through the other two cores.

Thus two or more carriers all have the same singleton leaf set. Any of
the other five cores has only one spare slot, giving at most one
carrier in this case. In general the only carrier has at most six
selected leaf spokes. Edges meeting a core are at most 6·7−15 because
each of the 15 ambient clique edges is counted twice in the sum of the
six ambient core degrees. There are at most 33 selected edges in this
support. Unmatched–unmatched edges are absent in H by maximality.

## At most five matched edges

Use Tutte–Berge in H. Let U be its witness set, k the matching number,
d=k−|U|, and for a component C of H−U put j=floor(|C|/2). Then
d is the sum of j. Use at most 7|U| edges meeting U and at most
j(2j+1) edges in a component. At j=4 cap the component bound at
31 by the degree sum. For k≤4 the resulting upper bounds at
d=0,…,4 are 28,24,24,28,31. For k=5, the bounds at d=1,2 are
31. For the four cases left:

- *d=0.* To reach 35 the five cover vertices must be ambient
  independent and have seven selected neighbors each. For two of
  these vertices x,y, if their common ambient neighbor set has size
  q≤3 there are at least four true neighbors of each exclusive to
  that old vertex, and all cross edges between the two exclusive
  sets are forced by strength. Four on each side then give a
  ten-cycle: together with x and y they form a K5,5 with just
  the edge xy missing, which is Hamiltonian. Each consecutive pair on a
  chosen five-cycle of old vertices therefore has at least four
  common points. Hall gives distinct representatives for the five
  pairs unless all sets are the same four-set R. In that case use
  consecutive x,y,z and any other old vertex w. For each of xy and
  yz use a length-three path via an exclusive true neighbor of each
  endpoint; all needed bridges are forced. Choose y's two interior
  neighbors distinct, and choose x's and z's interior neighbors
  distinct from one another. The latter two are outside both R and
  the ambient y-neighborhood, so the choices do not collide. Close
  through w via two distinct points of R, for ten edges.
- *d=3.* To reach 35 there is one true K7 component and two
  old vertices in U, each with seven selected neighbors outside U.
  If an old vertex x sees at most three core vertices, at least
  four of its true neighbors are outside the core and U. Each
  of those has at least three core contacts: their contact union
  with x must cover the core's selected edges and so have size at
  least six. Two such neighbors give a four-edge outer path
  between distinct core vertices; a length-six core path closes
  a C10. Thus both old vertices have at least four core contacts,
  impossible with only seven total spare core degree slots.
- *d=4.* To reach 35 there must be one component on eight or nine
  vertices with at least 28 selected edges. On eight vertices it
  is a degree-saturated K8 and no selected edges outside it can be
  strong to its edges. On nine vertices with ambient minimum degree
  at least two, the [dense-core endpoint check](DEGREE9.md) gives
  at most two contacts per outsider. A selected edge wholly outside
  cannot be strong to all inside edges: its endpoints leave at least
  five vertices untouched, and five independent vertices would omit
  at least ten of the 36 possible edges, while at most eight are
  missing. The sole vertex of U contributes at most two spokes, for
  a total at most 33. Otherwise the connected ambient component has
  a degree-one vertex. Delete it to get an eight-vertex set with
  at least 27 selected edges; at most two ambient degree slots
  leave it. No wholly outside selected edge can be strong to the
  core, giving at most 29.
- *d=5.* A split contributes at most 31+3=34 (the largest
  split has indices 4+1). For an unsplit component with at least
  35 selected edges, its ambient graph on at most 11 vertices
  has circumference at most nine: a Hamilton 11-cycle would
  otherwise force at most 30 edges by Bondy. Use the
  [block argument](DEGREE9.md). Choose a block with two disjoint
  selected edges; each component outside the block has at most one
  attachment into it. Thus all other selected edges are spokes
  directly into it, at most one per exterior vertex. If no such
  block exists, selected edges in each block form a star or triangle
  and their total is at most 15. For suitable blocks of orders at
  most eight, nine, and ten the bounds including spokes are 31,33,
  and 33. At order eleven, [Kopylov's theorem, including
  equality](https://arxiv.org/html/1704.02866#Thmtheorem1.3), gives
  35 only for H_{11,10,4}. That graph has a degree-ten vertex, so
  cannot occur at cap seven.

## Replay

Run `node check_cap7_supports.js` and `python3 check_witness_and_carriers.py`.
The second command checks all 2,010 relevant pairs of minimal carrier
contact masks and the entire witness. The upper proof uses the previously
replayed dense-core endpoint lemma from the cap-nine proof.
