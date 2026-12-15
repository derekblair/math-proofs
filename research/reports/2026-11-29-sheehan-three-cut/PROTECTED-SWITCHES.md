# One- and two-arc limits for protected simple switches

A simple switch is a second Hamilton cycle whose edge-set symmetric difference with the given red Hamilton cycle is one alternating cycle. Let e be a specified red edge to retain. Blue means the complementary 2-factor.

## Why a fixed protected edge is a meaningful target

For the whole class of simple quartic graphs, a universal unrooted simple-switch theorem would imply a switch retaining any specified red edge on any input. Take two copies with e=xy removed and join x to x and y to y across the copies. All Hamilton cycles must use both cut edges. If the alteration is one alternating cycle, it lies entirely on one side; putting e back on that side gives the required protected switch. Conversely such a switch lifts within either copy. This is not an equivalence within a subclass requiring 4-edge/vertex connectivity, since the new cut has size two.

## Sufficient conditions inside a linear red order cut at e

1. A nonempty consecutive interval with a blue perfect matching suffices. Peel its endpoints while they are paired to each other by the matching. One cannot end at two consecutive red neighbors paired by a blue edge. Add a synthetic edge closing the remaining red path. Together with the matching this is a simple cubic graph. The switch theorem of [Deligkas–Mertzios–Spirakis–Zamaraev, Theorem 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol170-mfcs2020/LIPIcs.MFCS.2020.27/LIPIcs.MFCS.2020.27.pdf) retains its chosen first edge; choose the synthetic closure. Replace that path in the original cycle. There is no requirement that the interval be a shore of a cut of size two.
2. Two disjoint nontrivial red arcs with a blue matching on their combined vertices can also suffice. Put red joining edges between the two arcs to complete their red cycle, and assume the joins do not already appear among the chosen edges. Assume the red arcs plus blue matching are bipartite and one synthetic join has both ends in a single color. Apply the cubic simple-switch theorem keeping that join. Any Hamilton cycle retaining it but omitting the other synthetic join would give a spanning path between its same-color endpoints in the bipartite fragment. The fragment has equal color classes because of the blue perfect matching, and an even-order spanning path has opposite-color ends. Thus the switch retains both joins, and can be glued into the original exterior without changing e.

When H alternates between two groups and blue stays within each group, the second criterion simplifies further. The matching must cross between the two chosen arcs, since within each arc the bipartition is the restriction of red-position parity, up to a flip. The arcs must have equal lengths and opposite coloring phases. A same-color first join and a same-parity blue matching then force an even length and equal parity of arc starts. On the first twelve-vertex fixture below this finds a direct switch using [0,1] and [4,5].

## Exact obstructions: neither sufficient condition is universal

The sixteen-vertex graph H=0,1,…,15,0, with blue cycles

    (8,2,4), (6,12,10,14,0), (5,7,11,3,13,1,9,15)

has the two odd components separated along H by vertices of the even component. For the protected edge 15–0, no nonwrapping nontrivial interval has a blue perfect matching, and no two ordered disjoint nontrivial intervals meet the bipartite closure condition. The kernel scan tests all intervals and all ordered pairs directly, rather than assuming the simplification. The two color phases on the arcs are forced once the first synthetic join has same-color ends. Each selected matching is searched by pairing an initial unmatched vertex and recursing on the remainder. A separate deletion-and-BFS test on all 697 sets of at most three vertices found the graph 4-vertex-connected.

This is **not** a counterexample to the protected simple-switch theorem. A positive cycle retaining 15–0 is

    0,15,14,13,12,11,10,9,1,2,3,4,8,7,5,6,0.

The symmetric difference is the single alternating cycle 0,1,9,8,4,5,7,6,0. Two additional twelve-vertex controls separately defeat the one-arc and two-arc conditions. The Lean file checks the exact negative searches and the literal positive Hamilton cycles; the generic cubic gluing proofs above are written. No first-discovery claim and no resolution of Sheehan.