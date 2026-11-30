# Larger six-cut slices and a restriction on the anchored obstruction

## Exact census extension: six-cut shore of order ten

Using the existing [six-cut transfer](../sheehan-six-cut/SIX-CUT.md), extend the full normalized shore generation to order ten. Its 822,138 literal blue two-path presentations give 311,483 distinct local spectra with the identical port-alias convention. The untruncated 32 port-permutation joins below are in addition to the previously reported cases.

| Shore orders | Simple profile/label joins | Proposed joins | Minimum unordered Hamilton decompositions |
|---|---:|---:|---:|
| 6 and 10 | 837,500,440 | 877,136,128 | 16 |
| 7 and 10 | 4,801,434,576 | 4,973,760,544 | 16 |

These are exact counts of normalized profile combinations, not isomorphism classes, and they say nothing about other unexamined orders. The literal whole-graph verifier counts 264 and 333 ordinary Hamilton cycles in the two independently checked minimizers, respectively, with 32 decomposed cycles in each. It also recomputes the full 45 entries for 96 fixed-seed order-ten shore samples. The portable shell recipe uses the original verified generator and join. The graph transfer and finite parity Lean certificates remain in the parent report; this stage extends the exact computation, not the Lean graph proof.

## Between anchored endpoints, a 2-edge bottleneck supplies a factor

Recall the [saturated-separator reduction](../sheehan-saturated-separators/SATURATED-SEPARATORS.md): a simple graph \(H\) with exactly two unordered path decompositions into spanning \(x\)-to-\(y\) paths would yield a simple quartic counterexample with eight Hamilton decompositions. Suppose \(H\) has any such pair of paths. The endpoint degrees are two, and all other degrees are four. A two-edge cut in \(H\) must separate \(x,y\); otherwise each spanning path would have to cross it at least twice.

If neither shore is a singleton, on each side the two paths traverse the shore and connect the original terminal to one of the two named cut incidences. Complete each shore by adding a new degree-two terminal with one edge to each incidence vertex. When the two incidences coincide the two new edges are parallel, and their names still distinguish them. Each completed side is an anchored quartic-interior multigraph. Its number \(T_i\) of unordered path decompositions is positive even, by adding two named terminal-to-terminal closures and applying Thomason's same-cycle parity to one closure and one original edge incident at an endpoint. Local choices are glued by their named cut edges, with no extra factor: each global path uses exactly one of the two cut edges, so these already distinguish the two assignments. The anchored count is therefore \(T(H)=T_\mathrm{left}T_\mathrm{right}\), a multiple of four.

Likewise a separating vertex cannot be an endpoint: deleting an endpoint from a spanning path leaves a connected path. Removing an interior separating vertex leaves exactly two components containing \(x,y\) separately. Restricting to each component plus that vertex gives a positive even anchored count. There are two ways to match the two unordered local path pairs at the separating vertex, so \(T(H)\) is twice the product and at least eight.

Therefore an anchored obstruction with \(T(H)=2\) must be 2-vertex-connected and have no nontrivial 2-edge cut. These restrictions are necessary, not sufficient. A separate deterministic-seed annealing probe of 35,000 proposals each at orders 13, 15, 17, 19, 21 and 23 found no such obstruction. The initial explicit path pair at each order has exactly four decompositions and remained best; proposal counts and witnesses are reproduced by `node anchored-search.js 13 35000`, changing the order as desired. It is a heuristic search, not a complete census.

## Replay

Run `bash verify-ten-extension.sh <new-output-directory>` for exact order-ten generation, the two all-profile joins and literal checks. C++20 and Python 3 are needed. No general lower-bound, main Sheehan, or priority claim is made.
