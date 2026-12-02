# A four-cut product formula for the number of Hamilton decompositions

Let G be a simple quartic graph with a nontrivial four-edge cut.
Label its cut edges once and use the same four labels on both shores.
For each of the three perfect matchings q of the labels, let S_X(q) be
the number of spanning path decompositions of shore X into the two
labeled endpoint pairs of q. These are edge-disjoint paths covering
every shore vertex on both paths, not a disjoint path cover. Each
path must be spanning. The two paths are distinguished by the
pairs they join; if the actual endpoint sets are identical, the
chosen label pairs still distinguish them. If a joining pair has a
coincident endpoint, S_X(q)=0 (a nontrivial shore has more than one
vertex).

The number D(G) of unordered Hamilton decompositions is exactly

    D(G) = Σ_q S_left(q) S_right(q).

In any decomposition each Hamilton cycle crosses the cut exactly twice:
it must cross at least twice, and between them there are four cut edges.
The restrictions are the two spanning paths on each shore. The same
pair of labels joins a given cycle on both shores. Conversely match
the same labels across the cut to combine the two paths for each pair.
The two resulting cycles span, and all edges are used once. Orienting
the pairs by which contains label 0 avoids any hidden order factor.

Every S_X(q) is even. For loopless endpoint pairs, add one labeled
closure edge per pair. The completion is a quartic multigraph.
Separating the closures in a Hamilton decomposition is exactly the
path-decomposition condition. [Thomason's Theorem 2.1](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf)
gives evenness. If G has a Hamilton decomposition then each shore
contains two edge-disjoint spanning paths; simplicity forces order
at least four, safely within Thomason's hypotheses. If G has no
decomposition then D(G)=0 directly. Thus **4 divides D(G)** for
every such nontrivial four-edge cut, including coincident ports.
[Lean](CutProduct.lean) checks the divisibility arithmetic;
the graph bijection above is not fully formalized.

## Small-shore exact classification of the possible minima

The C++ replay uses one given decomposition restricted to a shore:
relabel its red path as natural order and enumerate every blue
permutation edge-disjoint from that path. For each candidate and
each q count literal spanning paths across the pair containing
label 0 and check that all remaining edges give a connected spanning
path across the other pair. The remaining degree profile is forced
by which port incidences are consumed, so connectivity suffices.
This includes even the cases where different red and blue labels
name one vertex.

Shore orders 4,5,6,7,8,9,10 generate, respectively,
2,14,90,646,5,242,47,622,479,306 blue presentations.
Grouping by the three exact split counts and the coincident port pairs
leaves 685 profile representatives. In joining two shores the sole
additional simplicity restriction is that no pair of distinct cut
labels is coincident on both shores. Then evaluating all profile dot
products determines the minima in this class, with both shore orders
at most ten:

- orders 8–10: minimum 12;
- orders 11–20: minimum 16.

The Python audit independently recomputes all 685 representative
profiles and verifies the literal Hamilton decomposition counts of
all 13 global minimizing fixtures, without using the transfer
formula for those final checks. Reproduce with

    c++ -O3 -std=c++17 shore.cpp -o /tmp/shore-profiles
    /tmp/shore-profiles 4 10 > shore-spectra.txt
    python3 audit-shore.py shore-spectra.txt

This is not a bound for unexamined shore orders or graphs without
a suitable cut. In particular the general conjectured bound at
large orders remains separate from this calculation. The primary
[Skupień constructions](https://doi.org/10.1016/j.disc.2008.11.003)
give simple graphs with sixteen pairs at arbitrarily large sizes.
No priority claim is made.
