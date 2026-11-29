# C10-free strong cliques at degree caps zero through four

| Maximum degree at most | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Maximum strong-clique size | 0 | 1 | 5 | 10 | 18 |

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
The degree-four upper proof is not yet in Lean. No priority claim.
