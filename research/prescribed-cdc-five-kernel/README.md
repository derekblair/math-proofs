# Bounded-shape and explicit witness kernel for robust marked trees

Let T be a finite tree with internal degrees 3 and distinct leaves marked by k
labels. The quotient identifies leaves with the same mark, retaining separate
edges. Call T **robust** if any cut separating its marks has size at least 4.
A flow is a nonzero F2² color on every edge with XOR zero at every vertex of the
quotient. This is an abstract marked-tree result; the conclusions below do
not settle the five-circuit case, and expanding the quotient marks to cubic
cycles may require separate girth and cyclic edge-connectivity checks.

## Two-cherry reduction

Assume all robust (k−1)-mark trees have flows. A cherry means an internal
vertex with two leaf neighbors, and its stem is its third incident edge.
If two distinct cherries have identical unordered pairs of distinct marks
{a,b}, then T has a flow.

Indeed, merge a,b; robustness is preserved because cuts that separate the
merged marks were already eligible old cuts. Pull back a flow from the
(k−1)-mark quotient to the original. Only a,b can have nonzero XOR, with one
common defect d. Toggling a cherry (exchange its two leaf-edge colors)
does not disturb its central vertex and adds its stem color to both defects.
If its two stems have distinct colors, their toggles span F2²; if their
common color is c and d is 0 or c, the correction is immediate.

Otherwise d and c are distinct nonzero colors. Consider the two edges of
color d in the cherries, one per cherry, each incident with a or b. If they
end at different marks, toggle just the first cherry. The defect becomes
d+c, the other nonstem color, and the two edges of this new defect color now
end at the same mark. (The first toggle reverses one orientation; switching
the distinguished color reverses both.) Reset d to the new defect if needed.
In the subgraph with colors d and c, a,b are the only odd-degree vertices:
zero XOR means the two color count parities agree, and defect d means they
differ. By handshaking they lie in the same component, so a simple path
connects them. If it uses either stem it must also use that cherry's d-edge,
since its center has just two incident edges in the subgraph. It cannot use
both stems, as both such edges meet the same endpoint a or b. Swapping d
and c along the path changes both defects to c and neither changes the
other vertices' XOR nor the untouched cherry's stem. Toggle that untouched
cherry to finish.

A monochromatic cherry can be replaced by a single leaf of that color.
For any fixed mark partition, putting the cherry center on its leaves'
side costs at most one crossing edge, and the opposite choice costs at
least two; thus the minimum mark cut is unchanged. The local XOR at the
mark is the nonzero stem color and can be realized by two distinct other
nonzero colors, so flow existence is unchanged in both directions.

## Explicit kernel for the first failing k

Assume all robust (k−1)-mark trees have flows, and suppose a robust k-mark
counterexample exists, with k≥2. First suppress monochromatic cherries until
none remain. Distinct cherries cannot repeat an unordered mark pair, by the
previous argument. Put q=k(k−1)/2. The tree induced by internal vertices
has at most q leaves (the cherries); its degrees are 1, 2 or 3. There are
at least two leaves of this internal tree: each mark has degree at least
four by robustness, and therefore the original tree has at least 4k leaves.
Suppressing its degree-2 vertices yields at most 2q−2 vertices and at most
2q−3 edges, by the degree-sum formula. Each edge stands for a shaft, a path
of degree-2 internal vertices each bearing exactly one marked pendant leaf.

Choose one mark as root. For every other mark, choose four pairwise
edge-disjoint simple paths to it, using the edge form of Menger's
theorem. A simple path touches at most k distinct marks and uses at most
2k−2 pendant edges (one at each endpoint and two at any intermediate
mark). Protect their positions on the shafts. Across all families at most
B=8(k−1)² shaft positions are protected, so all shafts together have at
most 2q−3+B unprotected contiguous gaps between protected positions or
shaft endpoints.

A nonempty uninterrupted shaft block with even multiplicity of every
mark may be deleted and its path replaced by one edge. Any flow on the
shortened tree extends: if its replacement color is c, alternate c and
a fixed different nonzero d on the original path. The first and last
edges have color c because the number of removed internal vertices is
even. Use the same nonzero color c+d on all removed pendant edges.
They contribute zero to each mark, and the internal balances hold.
Thus a bad tree stays bad. The four certified paths in each family
survive: a path reaching a deleted block has no way to use a pendant
edge of the block (that position would have been protected), so it
traverses the whole block. At most one path in any given family does
this, and the replacement creates no overlap. Those path families
still imply robustness for every mark-separating cut.

Any gap of length at least 2^k has 2^k+1 prefix parity vectors among
only 2^k possibilities. Two equal vectors bound a deletable block.
Repeat until all gaps have length at most 2^k−1. This leaves a bad
robust tree with at most

    I = 2q−2 + B + (2q−3+B)(2^k−1)

internal vertices and at most 2I+2 total vertices (a cubic tree with I
internal vertices has I+2 leaves).

For k=5, using the robust four-mark result, I=4641 and the entire uncontracted
marked tree has at most 9284 vertices. It also has at most ten cherries,
eight remaining branch nodes, and seventeen shafts. No enumeration up to
this size is claimed. Fixed-k decidability already follows by finite state
closure on the k-mark XOR sets and clipped terminal cuts; the new value of
this reduction is the explicit O(k² 2^k) witness bound at the first bad k,
and the bounded-shape restriction, not decidability itself.

## Checks

`control.py` enumerates all normalized locally balanced assignments on a
literal 20-leaf, 5-mark robust tree with two repeated cherries. Independent
unit augmenting paths check root-to-mark edge connectivity. Among the
assignments, 216 have nonzero split defects, equal stem colors distinct
from the defects, and initially opposite cherry orientations. The exact
graph edits turn each one into a flow, checking all vertex XORs.
`Cherry.lean` kernel-checks two local finite-color lemmas by ordinary
`decide`. The graph and Menger reduction above is written, not a full
formal Lean verification.

## Context and replay

The four-mark prerequisite is the sibling
[four-circuit quotient theorem](../prescribed-cdc-four-circuit/README.md).
The [published Problem 5.1](https://doi.org/10.1016/j.ejc.2019.06.006)
uses cyclically four-edge-connected cubic graphs of girth at least five;
the abstract robust marked-tree model here retains only the necessary
terminal cut condition. The classical ingredients are the binary-flow
parity rule, Kempe switching, and edge Menger. The bound, not historical
priority of those ingredients, is the new assertion.

    sha256sum -c SHA256SUMS
    python3 control.py | diff -u CONTROL.log -
    lake env lean Cherry.lean | diff -u LEAN.log -
