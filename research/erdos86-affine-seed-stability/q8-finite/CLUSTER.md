# Exact optimization over two finite facet pools

This is a restricted search space, not the unrestricted Q8 problem.
We combine parallel Q7 facets by maximum independent connector sets.
Under arbitrary relative cube isometry, the **180** stored labelled
representatives of Minamoto's finite 304-edge Q7 catalogue give a
maximum of exactly **680** when both facets come from this catalogue.
It does not follow that every 304-edge Q7 graph is on that list.
WITNESS680.txt is a 680-edge construction in this class (rows 16,16,
no coordinate permutation, translation 77; 72 connector vertices).

The larger pool uses the 180 catalogue facets and all coordinate
facets from the 49 exact gauge states in RADIUS9.md. Deduplicating
identical labelled facets gives **604** graphs. The optimum of this
large pool is exactly **682**: the seeds already give 682 and the
complete search rules out 683, including all mixed pairs. Each side
may be independently isometric to its stored input. Factoring out a
common isometry leaves 7!*128=645,120 relative alignments.

For a pair of fixed facets A,B and a relative isometry, the crossing
edges are indexed by Q7 vertices. To form no square across the layers,
the chosen crossing vertices must be an independent set of A∩B.
The lift optimum is e(A)+e(B)+128−matching(A∩B), because the
intersection is bipartite. Hence a matching of size strictly larger
than e(A)+e(B)+128 minus the target rules out that target.

## Common-core pruning

Group labelled masks by a deterministic greedy rule with a lower
bound on the intersection size (no assumption that the resulting
clusters are optimal). On each cluster compute the literal bitwise
intersection of all its members. For a pair of clusters and a
relative alignment, the matching on the common-core intersection
is a certified lower bound for every member pair in that product.
Test the largest relevant target cutoff across the pair of clusters,
using max member edge count on each side. If this test does not
rule out the whole product, check every corresponding pair.
For the same group restrict to member indices in increasing order
with equality; swapping the two chosen facets inverts the relative
isometry, and the full group of isometries is tried. Use the same
convention for distinct groups. Every skip is justified by an actual
matching constructed by a mask-based greedy pass or by augmentation.
Both matching routines only use literal intersection edges.

The mask-based pass keeps a bitmap of free vertices. In each
direction, match all available pairs with both endpoints free;
they are disjoint within that direction. Translation x↦x XOR t
permutes bitmap positions; the direction's own translation bit
does not affect a lower-endpoint edge mask. A greedy matching only
certifies a lower bound. If it is too small to exclude the target,
the exact augmentation code checks the remaining cases.

## Replay

    python gauge_components.py
    python pack_clusters_all.py 270 > CLUS604.in
    g++ -O3 -std=c++20 splice_cluster_all.cpp -o splice604
    ./splice604 0 97 < CLUS604.in
    g++ -O3 -std=c++20 cluster_controls.cpp -o cluster_controls
    ./cluster_controls < CLUS604.in

    python pack_clusters.py 288 > cluster288.in
    g++ -O3 -std=c++20 splice_goal.cpp -o splice_catalogue
    ./splice_catalogue 0 40 55 < cluster288.in
    ./splice_catalogue 0 40 56 < cluster288.in
    python cluster_audit.py

The third parameter for the catalogue executable is the maximum
permitted matching size (55 for target 681 and 56 for target 680).
The 681 scan uses the exact bounds of the catalogue and has no
witness. Full captured logs are CLUSTER-604.log (97 groups) and
CLUSTER-CATALOGUE-681.log (40 groups); each row has an independently
checked alignment count. The 604 pool has 117,869,875,200
pair-alignments, with 117,817,208,397 discharged by common-core
certificates and 52,666,803 individual checks. The catalogue scan
counts 10,509,004,800 pair-alignments. The independent audit directly
reconstructs WITNESS680.txt and tests all 1,792 squares. The C++
control checks 1,000 exact translations, matching lower bounds,
and independent-set recoveries. No Lean proof of these exclusions.
