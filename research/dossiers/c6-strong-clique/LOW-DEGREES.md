# Exact C6-free strong-clique profile at low degrees

Together with the sharp bound for Δ ≥ 5, the maximum under an ambient
degree cap Δ is

| Δ | 0 | 1 | 2 | 3 | 4 | ≥ 5 |
|---|---:|---:|---:|---:|---:|---:|
| maximum | 0 | 1 | 5 | 8 | 11 | 5Δ − 10 |

At degree zero there are no edges, and a graph of degree at most one is a
matching. At degree two, the radius-two ball of any edge in the line graph
has at most five edges, and a 5-cycle attains five. For caps three and four,
the upper bounds use the independent all-exact Python replay below.
No Lean upper bounds are claimed here.

## Attaining examples

For cap three, take K₃,₂. Add an internally disjoint length-three path
between two vertices on the size-three side. Select all six bipartite edges
and the two path end edges. The latter are strong to each other through
the middle path edge. Each is strong to every base edge through its hub.
Every base path between the hubs is even, so any cycle containing the
added path is odd. There is no 6-cycle in the five-vertex base.
The exact seven-vertex representation is checked in the replay and
[verified in Lean](C6CapThreeWitness.lean).

For cap four, the [one-chord counterexample](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean)
gives a Lean-checked example of size 11. The replay checks another
ten-vertex ambient graph, with 11 selected edges, degree exactly four,
and no 6-cycle.

## Upper bound

Every selected edge touches the endpoints of a maximum matching.
Five disjoint selected edges would force the hairy K₅ scaffold verified
in the main dossier, so no matching size above four can occur at these
caps. The support is enumerated as in the main proof, discarding
supports that exceed the cap. The numbers of supports by matching
size 1, 2, 3 and 4 are 1, 5, 8 and 1 at degree three, and 1, 5, 23 and 10
at degree four.

An outside vertex is represented by its ambient support neighbors A and
a nonempty subset T of the allowed selected ports. The replay enumerates
multisets of these pairs in sorted order. It inserts an edge between
two outside vertices only if their selected spokes cannot all be
strong-adjacent without it. Any other outside edge can be deleted:
it is not selected, does not help any other pair of selected edges, and
can only increase degrees or create cycles. An outside vertex with
no selected port likewise need not be kept.

The replay rejects opposite matched endpoints with distinct selected
outside neighbors, since their two spokes would augment the matching.
It checks degree and actual 6-cycles on the full graph of the retained
vertices, and uses the exact clique number of the still-compatible
internal selected edges. For pruning, each matched pair contributes
at most the larger of the two remaining active rooms or two if both
sides are active. This is a bound on future selected spokes: opposite
ends can only share one outside vertex. The replay excludes sizes 9
and 12 at caps three and four, respectively. It also prints the
stronger per-matching upper bounds it checks.

```sh
python3 -B exact_low_c6.py
sha256sum -c SHA256SUMS
```

See `exact-low-replay.log` for the independent replay output and
[the main dossier](README.md) for the Δ ≥ 5 proof and Lean status.
