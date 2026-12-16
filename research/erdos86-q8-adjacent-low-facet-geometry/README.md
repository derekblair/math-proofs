# Q8 adjacent anchors: only eleven or thirteen crossings remain

The result concerns a square-free 683-edge candidate with exactly 41 even squares, both odd-degree defect sets of weight eight, and adjacent opposite anchors. The preceding exact work rules out seven and nine crossings on the joining axis. This packet rules out every other joining-axis count except **11 or 13**. It does not rule out either of those counts, other anchor geometries, other even-square counts, or an unrestricted 683-edge graph.

1. [Facet symmetry and differences](LOW-FACET.md) excludes equal facets at 683 edges, rules out nonzero facet differences below 20 and at 22, classifies size 20, and excludes 19 and 21 crossings. In the weight-through-14 argument, the reference to a simple three-edge repair is to a **Q7 subgraph**, which cannot contain a triangle.
2. [Seventeen crossings](C17.md) classifies a difference of size 24 as a hexagonal coboundary and excludes the two possible unequal-facet routes.
3. [Fifteen crossings](C15.md) excludes the case even without the 683-edge/square-free constraints, under the same E=41 adjacent-anchor assumptions. This uses exact degree-boundary route enumeration and Euler trail checks at difference size 26.

Run `bash REPLAY.sh` with Python 3/NumPy, Node.js and a C++17 compiler. The archives retain the independent source manifests and logs. The first replay also reconstructs two surviving equal-facet halo instances and exhausts their exact integer constraints (61,438 visits total). These are scoped analytic and computer-assisted checks, not a Lean formalization or a determination of the full extremal problem.
