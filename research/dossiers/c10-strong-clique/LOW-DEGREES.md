# C10-free strong cliques at degree caps zero through six

| Maximum degree at most | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum strong-clique size | 0 | 1 | 5 | 10 | 18 | 22 | 28 |

The degree-four upper bound passes two independent finite replays.
The [attaining graph](C10CapFourWitness.lean) is kernel-verified in Lean
4.34.1: the circulant on residues modulo 9 with offsets ±1 and ±3 is
4-regular, has exactly 18 edges, and every pair is strong.
The absence of a 10-cycle follows from its nine vertices. The proof does
not claim novelty for the circulant graph itself.

Caps zero and one follow directly. At cap two at most five edges lie
in the line-graph radius-two ball of any fixed edge, and the 5-cycle
attains five. At cap three, [Andersen's ten-color theorem](https://www.sciencedirect.com/science/article/pii/0012365X92906789)
bounds the size by ten, and the [seven-vertex Lean witness](https://github.com/derekblair/math-proofs/blob/1512f9b6e0eb9d1e4a05ca6fd7fb15f5b305a5fa/research/dossiers/c8-strong-clique/C8SmallDegreeWitnesses.lean)
for ten edges at degree three is too small to contain a 10-cycle.

## Degree-four upper check

Choose a maximum matching of size k in the graph H of selected edges.
Any two matched edges share an ambient connecting edge. The exact
scaffold census under cap four is 1, 1, 4, 19, 57, 0 for k=1,…,6.
Thus k≤5. If k≤2 the elementary bound kΔ+k+binom(k,2) suffices.
Extend the other paired scaffolds by arbitrary allowable edges
on the matched support: k=3,4,5 give 72, 1,439 and 187 charts.

Unmatched vertices are independent in H. Represent any retained
exterior vertex by its support contacts and a nonempty subset of
valid selected spokes. The replay enumerates multisets of these
pairs in sorted order. It forces the ambient edge between exterior
vertices exactly when needed to give a bridge between two selected
spokes: any actual strong clique must include those forced edges.
Other exterior edges and vertices with no selected spokes can be
removed without affecting strength. It rejects excess degree or
any 10-cycle in the complete forced projection, and rejects
opposite selected ports with different exterior neighbors by
matching augmentation. On the support, the maximum size of the
remaining compatible internal strong clique is computed exactly.
The paired room bound under the same augmentation argument is
used only to prune. This excludes 19 selected edges in every
charted support. It proves an upper bound, not uniqueness.

Run `bash replay-low.sh` for the exact replay; see `exact-low-replay.log`.
The [Lean proof](../../../lean/MathProofs/C10StrongClique.lean) now proves the degree-four upper bound by a different counting argument. No priority claim.

## Degree-five optimum: 22

Take K5,4 and add a new three-edge path joining two distinct vertices
on the side of size five. Select all 20 original edges and the two
ends of the new path, but not its middle edge. The ambient graph has
maximum degree exactly five. No cycle of length ten occurs in K5,4,
since a bipartite 10-cycle needs five vertices in each part. A cycle
using the exterior path uses it in full and returns between the same
side of the bipartite graph, making an odd cycle.
[The actual 11-vertex witness](C10CapFiveWitness.lean) verifies in Lean
4.34.1 that the selected graph is a subgraph, has 22 edges, is strong
in the ambient graph, and the ambient graph has degree cap five and
no 10-cycle. The [Lean proof](../../../lean/MathProofs/C10StrongClique.lean)
now also gives the upper bound. Its proof for five matched pairs uses
[forced contacts](../../../lean/MathProofs/C10StrongClique/Contacts/Five/Main.lean)
and counts on the support. The external replay below is separate.

The degree-five minimal skeleton counts at sizes 1–7 are
1, 1, 4, 19, 238, 6, 0. At k≤3 the elementary kΔ+k+binom(k,2)
bound gives at most 21. The exact cap-five replay builds all support
completions by increasing edge count, removing a graph only after
checking a pair-preserving isomorphism. It checks all 12,120, 66,828
and 11 support charts at k=4, 5 and 6. Use:

```sh
node replay-cap5.js
```

The search uses the same forced projection as at cap four. It allows
repeated exterior types and branches over all nonempty true spoke
masks inside each ambient contact mask. It retains only outside edges
forced by strong adjacency. For a newly added exterior vertex it
checks degree and every possible new 10-cycle via an old simple path
of length eight between two of its neighbors. The exact clique of
compatible internal edges bounds the inside part. The exterior count
is bounded by matched-pair room and, independently, a capacity
packing relaxation: ignoring exterior interactions can only increase
the bound. A dominated contact mask can be dropped from this
relaxation when a subset has at least as many true spokes. No
unbounded host order or number of exterior vertices is assumed:
every retained exterior vertex uses positive support degree room.
There is no 23-edge possibility. The same code recovers the
22-edge value from the witness support as a positive control.

`bash replay-cap5-charts.sh` independently regenerates the same
scaffold and ambient support counts in C++17. It does not independently
replay the entire JavaScript packing search.

## Degree-six optimum: 28

Start with K6,4 and choose two distinct vertices on the side of size
six. Attach two new leaves to each of the chosen vertices. Add all four
edges from one pair of new leaves to the other. Select all 24 original
edges and the four spokes, but none of the four new bridges. The
maximum ambient degree is six. Any opposite-group pair of spokes has
a bridge between its new endpoints; same-group spokes share their
hub. Original edges are pairwise strong and each is strong to every
spoke via the complete bipartite part.

The original and the attached subgraphs meet only at the two hubs.
A simple cycle confined to either part has at most eight vertices
in the original part (its smaller bipartition side has size four),
or at most six vertices in the attached part. A cycle using both
consists of a path between the hubs in each part. Every such original
path has even length because the hubs are on the same side. The
attached part is bipartite with the hubs on opposite sides, so every
such joined cycle has odd length. In particular there is no 10-cycle.

For the upper bound, take a maximum matching of size k in H. If
k≤4, use a Tutte–Berge witness S. A component of H−S with
j=floor(order/2) contributes at most min(binomial(2j+1,2), 3(2j+1))
edges when j≥1, and zero for j=0. These bounds for j=1,2,3,4
are 3,10,21,27. Edges touching S contribute at most 6|S| and
|S|+sum j=k. Checking the partitions of at most four yields 27
as an upper bound. The exact paired-scaffold census at cap six
is 1,1,4,19,238,236,0, excluding k≥7. At k=5 and 6, all
808,548 and 6,527 support completions respectively are checked.

The replay adapts the cap-five method, including capacity dominance,
matched-pair room, and exact compatible internal clique bounds. Within
an exterior contact type it enumerates every nonempty feasible true
spoke subset. Only forced exterior edges are retained. The node
search excludes 29 selected edges across the entire cap-six support
census. Run `node replay-cap6.js` and compare with
`exact-cap6-replay.log`. The [formal proof](../../../lean/MathProofs/C10StrongClique.lean)
gives the same upper bound independently of this replay.

### An alternative proof for five matched pairs at cap six

The [Lean proof](../../../lean/MathProofs/C10StrongClique/Six/Main.lean)
of `Six.five_pairs` proves `¬ C10Profile.Obstruction 6 5` and also
excludes five matched pairs at cap seven. It uses no enumeration
of support graphs.

Assume there are exactly 29 selected edges in H with matching number
five. The ambient graph G has maximum degree six and no ordinary
ten-cycle. We use two observations repeatedly.

* In a set C spanning e selected edges, an outside selected edge uv
  requires at least ⌈e/5⌉ distinct vertices in C adjacent in G to u or v.
  These vertices cover the e edges by strength, and each has at most
  five slots left inside. At most 6|C| − 2e ambient edges can leave C.
* A graph J on ten vertices with no ten-cycle has an extension K on
  the same vertices in which every nonedge has degree sum at most
  nine, by [maximal extension](../../../lean/MathProofs/C10StrongClique/Density.lean).
  Take a nonedge xy of maximum degree sum in K with degrees r ≤ s.
  Then r ≤ 4, and the 9 − s ≥ r nonneighbors of y other than y
  have degree at most r in K by maximality of the sum.

#### Sets of ten and eleven vertices

No nine vertices span both 26 or more ambient edges and at least
11 selected edges. Otherwise there are at most two edges leaving
the nine. The first observation rules out every selected edge wholly
outside. If g ambient edges lie inside, the total selected count
is then at most g + (54 − 2g) ≤ 28.

More precisely, a set of ten spanning at least 23 selected edges
cannot span 27 ambient edges. Apply the extension observation to the
ambient graph on the ten. The sum of deficits from six in J is at
most six. For r = 2, 3 or 4 the r low degrees alone cost at least
r(6 − r) ≥ 8. Thus some vertex has degree at most one. Deleting
it leaves nine vertices with at least 26 ambient and 22 selected
edges, already excluded.

Nor can eleven vertices span all 29 selected edges. Work with H
on these eleven. Its total deficit from six is eight. Delete any
minimum-degree vertex w of degree m. We have 3 ≤ m ≤ 5 by the
ten-vertex bound and the degree sum. The remaining J has total
deficit 2 + 2m and minimum degree at least m − 1. Use the same
extension K. If r ≤ 2, then m = 3 and r = 2. The two low vertices
and w would all have degree three in H, costing nine units of deficit.

For r = 4 there are at least four vertices of degree at most four in
K. If m = 5, each such vertex has degree four in J and is adjacent to
w in H. This holds for every choice of w, since r ≥ m − 1. Thus each
of the eight vertices of degree five in H has at most one neighbor
among the three of degree six. Each of the latter needs at least
four neighbors among the eight, a contradiction.

Now let r = 4 and m ≤ 4. Let a,b,c count the vertices of K of
degrees at most four, exactly five and at least six respectively.
Then 2a + b ≤ 2 + 2m ≤ 10, so c ≥ a ≥ 4. A vertex of degree
four in K sees all c vertices. If c ≥ 5 all a would have degree
at most three, costing at least twelve units. Hence a = c = 4 and
b = 2, with equality in the deficit count and m = 4. Each of the
six vertices in the first two groups retains its K-degree in J and
is adjacent to all four in the third group. This gives a complete
bipartite graph with parts four and six. The four are saturated,
so w sees four of the six. Two such contacts and a path of length
eight between them in the bipartite graph close a ten-cycle.

This leaves r = 3. Here m ≤ 4, and three low vertices cost at
least nine units in J, forcing m = 4. The three have degree four
in H and see w. All eight units of deficit in H are used. Every
choice of w gives the same conclusion, so the four degree-four
vertices form a clique and each sees one of the seven degree-six
vertices. Those seven span 19 selected edges. An edge of the
four-clique has at most two contacts among the seven, since they
are saturated. This contradicts the first observation.

#### The matching decomposition

Use the [Tutte decomposition](../../../lean/MathProofs/C10StrongClique/Small/Barrier.lean).
Write U for the deletion set. Each component of H − U has index
j equal to half its order rounded down, with |U| + Σj ≤ 5.
Each old vertex in U pays for at most six edges. For indices
1, 2, 3, 4 the component bounds are 3, 10, 21, 27 by order
and degree. A component of index five would contain all 29 edges,
already excluded. If all positive indices are at most two, any
one of them loses at least two edges compared with paying six per
index, so none is possible. We next exclude indices four and three.

**Index four.** A component C must have at least 23 selected edges.
If another component has a selected edge, C must have at least 26
and has at most two slots left, impossible. Thus |U| = 1. Write x
for its vertex, e for the selected count in C, and t for x's ambient
contacts in C. We have e + t ≤ 26 by the ten-vertex bound if |C| = 9,
and by 2e + t ≤ 48 if |C| ≤ 8. In particular t ≤ 3.
There are at least 29 − e − t ≥ 3 distinct selected neighbors of x
outside C. Each needs at least 5 − t contacts in C. Hence
`54 − 2e ≥ t + 3(5 − t) ≥ 9`, contradicting e ≥ 23.

**Index three.** We have a seven-vertex component C with e ≥ 17.
At e ≥ 20 there are at most two slots left, so no selected edge
lies outside C. The total would be at most 42 − e. A second
positive component of index one requires e ≥ 20. One of index
two requires e ≥ 19 and at least eight edges on at most five
vertices. Two of those edges are disjoint (after fixing one,
at most seven edges meet it), requiring eight contacts in C when
only four are available. Since e ≤ 19 and 29 − e ≥ 10, this forces |U| = 2.

For an old vertex with t contacts in C, at least 23 − e − t
selected neighbors lie outside C and U, since the other old vertex
pays for at most six edges including a possible edge within U.
Let t be the smaller contact count of the two old vertices.
If t ≤ 3 then
`42 − 2e ≥ 2t + (23 − e − t)(4 − t)`.
For e = 17, 18, 19 the right side over t = 0,1,2,3 is at least
9, 8, 7 respectively, exceeding the left side. Hence both old
vertices have at least four contacts. This forces e = 17, four
contacts apiece and no other edges leaving C. Both old vertices
have selected neighbors outside C and U. Thus each four-set of
contacts covers all 17 edges. Its complementary triple is independent
in C. There are only four missing selected pairs in C, so the two
triples must coincide. The same four vertices then cover all 17
edges with at most four slots apiece, a contradiction.

#### A cover of five vertices

Now U covers all 29 edges, so |U| = 5. With m internal ambient
edges, the sum of selected exterior degrees is at least 29 − m
and at most 30 − 2m. Thus m ≤ 1. Choose three vertices x,y,z with
six selected exterior neighbors each. The other two, w,t, each
have at least five. The only possible internal edge is wt.

Write X,Y,Z,W,T for the respective ambient neighborhoods outside
U. For any two nonadjacent old vertices all selected neighbors
exclusive to the first (outside the second's ambient neighborhood)
see all selected neighbors exclusive to the second by strength.
Four on each side give a ten-cycle with the old vertices, as in
[the common-neighbor lemma](../../../lean/MathProofs/C10StrongClique/Common.lean).
Thus any two of x,y,z share at least three neighbors and each shares
at least two with each of w,t.

For a stronger bound, suppose two nonadjacent old vertices
p,q have at least three exclusive selected neighbors each. Denote
the exclusive sets by A,B and their common ambient set by R.
Assume R is nonempty. A third old vertex v cannot meet R and A.
Indeed, choose a in A seen by v, two more elements a',a'' of A,
three elements b,b',b'' of B and a common point u seen by v.
Then
`p,a',b,q,b',a'',b'',a,v,u,p`
is a ten-cycle. The same holds with A and B exchanged. Also v
cannot meet both A and B, since choosing a,b seen by v gives
`p,a,v,b,a',b',a'',b'',q,u,p`
for any u in R.

Consequently a full vertex p (one of x,y,z) cannot share just
two neighbors with q in {w,t}. A third full vertex sees at least
three neighbors of p and at least two of q. It must meet A.
It must also meet R or B since at most one member of q's
exterior neighborhood is unselected. This contradicts the strengthening.

If two full vertices x,y share exactly three neighbors R, then
each of z,w,t must meet R and miss both exclusive sets, since it
sees at least three neighbors of each. Thus all five see R and
the pairs xy,yz have no common points outside R. Take length-three
paths from x to y and from y to z via exclusive selected neighbors
outside R. Choose the two interior neighbors of y distinct, and
the interior neighbors of x and z distinct. Those two groups
are disjoint by adjacency to y. Close from z through w to x
using two different points of R. This is a ten-cycle.

It remains to consider |X ∩ Y| ≥ 4 for every pair of full vertices.
Go around the order x,y,w,z,t,x. The four mixed intersections
each have size at least three. If their union has size three,
all four equal a triple R seen by all five vertices. Use the same
two length-three paths on w,z,t and close via x using R. Here w,t
each have at least two exclusive selected neighbors and z has three.

Otherwise the four mixed intersections have distinct representatives.
Indeed if they all have size three and are not all equal, take an
element of one outside another, reserving the latter for last.
If one has size at least four, reserve that one for last. In both
cases greedy choice suffices. If |X ∩ Y| ≥ 5, take a fifth point
and obtain an alternating ten-cycle. If |X ∩ Y| = 4 and some mixed
intersection reaches outside X ∩ Y, take that point first, choose
for the other three mixed pairs, and finish with X ∩ Y.

Finally all four mixed intersections lie in R = X ∩ Y of size
four. Take the two length-three paths on x,y,w outside R. Each
of x and y has two choices outside R, and w has at least one.
The choices at y are exclusive to both its partners, and the
choices at x and w avoid Y. Thus the four interior points can
be distinct. Close via t using two different points of R, since
w and t each see at least three of the four and x sees all four.
This last ten-cycle excludes the cover and completes the argument.
