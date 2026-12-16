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
no 10-cycle. The upper bound below is not formalized in Lean.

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
`exact-cap6-replay.log`. This is an exact replay plus paper reduction,
not a Lean-certified upper bound.
