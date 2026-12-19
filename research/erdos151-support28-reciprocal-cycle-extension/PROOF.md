# A five-vertex reciprocal cycle is a removable configuration

In the order-62 support-28 surplus-six setting, consider two degree-ten
exceptions (a,b) with five ordinary common **high** neighbors (P).
They are automatically nonadjacent: otherwise the two high slots at an
ordinary member of P would be adjacent. This packet excludes this
architecture, not all cases of degree profile (9,9,10,10).

## Local chart

Use the protected degree-ten atlas at threshold (6-2(10-8)=2):
keep exactly the atlas rows with threshold exceeding 2, or infinity,
then reject any two high slots whose neighbor overlap is at least
(13-10=3). There are 335 rows. The two parents each already have five
high slots; this is the atlas maximum. The three charts with five
high slots all induce a 5-cycle on those slots, and every other slot
is adjacent to exactly two of them. The small atlas replay verifies
these properties from source.

Any edge within P has codegree two: at a member of P it appears
as a neighbor of both high slots, and the two common slots in the
ordinary chart are exactly the two low receiver slots. Thus each
cycle edge belongs to just its two parent triangles. At any member
(u) of P its two low receivers are already used by the two
cycle neighbors. Its four remaining neighbor slots consist of exactly
two exclusive neighbors of (a) and exactly two exclusive neighbors
of (b): the high slots each have four neighbors, with just two
common, so their union fills the six non-high slots.

The five non-high slots of the chart at (a) are disjoint from
the corresponding slots at (b). Indeed any such slot seen by both
parents touches two members of P in the chart at (a); at either
member it would be a third common slot of the two high parents.
Each non-high slot at (a) touches a nonadjacent pair of vertices
of P because its chart is triangle-free. The nonadjacent pairs
of a 5-cycle themselves form a 5-cycle. Since each vertex of P
has exactly two exclusive slots over (a), the multiplicities of
the five pair types satisfy \(m_{i-1}+m_i=2\) cyclically.
The odd cycle forces all five \(m_i=1\). Consequently the five pairs
of exclusive slots used by the five vertices of P form another
5-cycle (the line graph of the previous one).

## Edge-coloring extension

First color all edges outside (P) with no monochromatic triangle.
This is possible by edge minimality of the selected triangle-Ramsey
graph. The resulting five colors on the edges from (a) to its five
exclusive slots must coincide on some pair of slots of the auxiliary
5-cycle. Let \(u\in P\) be the vertex using that pair, and let (c)
be their common boundary color.

For (u), color its two high spokes (1-c). Color its two exclusive
edges on side (a) with (1-c) and its two exclusive edges on side
(b) with (c). All parent triangles are safe, because on side
(a) the boundary edges have color (c), and on side (b) the
incident colors differ. At the other four vertices of P, use
alternating high-spoke patterns (01,10,01,10) along the cycle with
(u) removed. Color every exclusive edge opposite its own high
spoke. All triangles through such a vertex and one parent are safe.

Each triangle through one member of P and two exclusive
neighbors uses one vertex from each side: two exclusive neighbors
on the same side cannot be adjacent, else they make a (K_4) with
the parent and the member of P. The two incident spoke colors
differ, hence the cross-edge color is immaterial. Finally choose
each low cycle-edge color opposite any agreeing pair of neighboring
high spokes. Two conflicting demands would require both endpoints
to have the same off-diagonal pattern (01) or (10). That never
happens on the alternating path or at the diagonal vertex (u).
These are all triangles meeting (P). The coloring contradicts
the choice of (F).

The same extension works for a reciprocal cycle of any length
when the exclusive-slot conclusions above hold: on even cycles
opposite patterns can alternate around the whole cycle; on odd
cycles it suffices for either parent-side graph of exclusive pairs
to be nonbipartite. In particular a group of exactly four common high
neighbors with a reciprocal (C_4) is also impossible: its two cycle
neighbors already fill both common low receiver slots at every member.
The remaining neighbors then split into two exclusive neighbors per
side by the ordinary chart. No parent atlas assumption is needed for
this (C_4) corollary.

## Reproduce

Run `bash replay.sh` alongside the earlier surplus-two atlas
generator. It regenerates the degree-ten input, verifies its hash,
checks all surviving five-slot charts, independently checks their
auxiliary pair cycles, and exhausts the \(2^{10}\) possible parent
boundary colorings. It is an analytic extension with finite local
atlas checks; it is not a Lean theorem or a resolution of Erdős
#151.
