# Problem 5.1 finite-search extension

This is an addendum to the bounded-census packet for
[Hoffmann-Ostenhof, Zhang and Zhang, Problem 5.1](https://arxiv.org/html/1711.10614#S5),
not a resolution of the problem. It reuses the induced dominating-tree
enumeration and exact quotient NZ4 recursion explained in that packet.

## Catalogue extensions

- **Full order 32** in the [House of Graphs cyclically-4-edge-connected
  snark catalogue, minimum girth four](https://houseofgraphs.org/meta-directory/snarks):
  1,764,950 input representatives. Number of labelled decompositions
  with k=1,2,3,4 prescribed components respectively:
  37,120,586; 62,594,502; 25,448,520; 0.
  Every quotient tested admits a nowhere-zero 4-flow.
  The corresponding existence for k≤3 already follows from
  the 2019 Proposition 3.3 / Theorem 3.6 proof and Corollary 4.8
  excluding the Petersen contraction exception for these inputs.
  The new bounded data are the labelled counts and no k=4 at
  this order; this is not a new general k≤3 4-flow theorem.

- **Unicyclic complement, full order 30** in the same minimum-girth-four
  catalogue: 139,854 graphs. Counts at k=1,2,3,4 are
  6,126,431; 6,703,515; 1,906,398; 0. No quotient 4-flow failure.
  This is a separate non-tree reconnaissance branch.

## Deliberately selected harder known graphs

The two 52-vertex counterexamples to the Petersen coloring conjecture
from [Goedgebeur et al., arXiv:2608.10028v4 §3](https://arxiv.org/html/2608.10028v4#S3),
[HoG 57244](https://houseofgraphs.org/graphs/57244) and
[HoG 57278](https://houseofgraphs.org/graphs/57278), have respectively
k-profiles (316,228,720,0,0) and (108,636,504,28,0) for k=1..5.
The [50-vertex Watkins snark, HoG 1427](https://houseofgraphs.org/graphs/1427)
has k-profile (480,340,300,0,420).
All tested quotients admit a nowhere-zero 4-flow; the checks with
k≥4 in this group exceed the scope of the 2019 k≤3 criterion.

A separate scan covers all 31 entries in the
[order 44, cyclic connectivity four, oddness at least four bank](https://houseofgraphs.org/meta-directory/snarks),
the smallest-order class of [Goedgebeur, Máčajová and Škoviera](https://arxiv.org/abs/1712.07867).
Their aggregate k-profile is (1196,1638,4362,320,0);
seven graphs supply the k=4 entries. Again every tested quotient
has a nowhere-zero 4-flow. This is an explicitly selected small
class, not the full order-44 catalogue.

## Reproduction

`large-seeds.in` is the normalized public edge data, not a copy
of the source PDF or API metadata. `make_large_inputs.py` reconstructs
it directly from the public adjacency matrices and static bank. The
full order-30 and order-32 catalogue files and the oddness graph6
bank are not redistributed. Their checksums are in UPSTREAM.sha256.
Commands:

    sh replay.sh --fetch
    sh replay.sh

The full order-32 replay may take several minutes. No proof that
larger witnesses do not exist is claimed. No Lean formalization
of the exhaustive scans is claimed.
