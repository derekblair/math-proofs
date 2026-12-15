# Parity transport with three or four exposed terminals

These are sufficient conditions for a second Hamilton cycle, not a resolution of Sheehan's conjecture. They use classical rotation and cubic closure parity; see [Thomason, 1978](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf). In particular, the first criterion allows an exterior path ending at an *interior* vertex, and the second trades two preserved omitted red runs for one of two complementary green bridges. They are not claims that two protected edges alone satisfy a parity theorem.

## 1. Three even terminals and a flexible exterior

For a simple graph H on at least three vertices, let p(a,b) count Hamilton paths with endpoints a,b (each unoriented path counted once). For any start a, make the usual undirected rotation graph on all spanning paths starting at a, with no prescribed first edge. A rotation keeps the start, adds an edge from the current end w to an interior pivot other than its predecessor, and reverses the tail after that pivot. It is invertible. There are exactly d(w)−1−1[aw is an edge] rotations, and distinct pivots give different new endpoints. Thus by the handshaking lemma the sum of p(a,w) over odd rotation-degree endpoints is even. Modulo two that endpoint set is the symmetric difference of the even-degree endpoints (other than a) with the neighbors of a. The sum of p(a,w) over neighbors of a equals twice the number of Hamilton cycles, by closing with aw and choosing either incident edge of a in the resulting cycle. Therefore the sum of p(a,w) over all other even-degree vertices w is even. With exactly three even vertices u,v,z, this gives
    p(u,v) ≡ p(u,z) ≡ p(v,z)  (mod 2).

Now take a proper odd-length red interval I, with endpoints u,v, and an interior z such that the complementary color gives a perfect matching on I minus z. The graph of the red path on I plus this matching has exactly those three even vertices. If there are already two u–v spanning paths, replace the original one. Otherwise p(u,v)=1, so there is a spanning u–z path. Let J be the complementary red interval, with red neighbor a of u in J. If there is any spanning path in the full induced graph on J from a to some w adjacent to z by a green edge, splice the u–z path, the bridge z–w, the exterior path and the red edge a–u. This produces a distinct Hamilton cycle. Choosing w to be the usual exterior neighbor of v is a redundant special case: the matched interval then extends by that vertex. The interior choice of w is not redundant.

## 2. Two omitted intervals and two bridge orientations

Take two disjoint red intervals J1=(a1...b1), J2=(a2...b2), each of length at least two, leaving two nonempty retained intervals I1=(u1...v1), I2=(u2...v2), also each of length at least two. In cyclic order the attachments are
    v2–a1, b1–u1, v1–a2, b2–u2.
Suppose the green graph on the retained vertices has a perfect matching. Let K consist of the two retained red paths plus that matching. Its four terminals have degree two and every other vertex has degree three. Denote the three terminal pairings by
    P0 = u1v1 | u2v2,   P1 = u1u2 | v1v2,   P2 = u1v2 | v1u2.
Let T_i count sets of two vertex-disjoint paths in K that cover K and realize pairing P_i. For each terminal edge e in a pairing, write h_e for the number of Hamilton paths in K whose endpoints are those of e.

Add the two individually labeled edges of pairing P_i to K, obtaining a cubic multigraph. A Hamilton cycle through a specified added edge e either uses e alone, counted by h_e, or uses both. In the latter case deleting the two added edges yields a two-path system of a different pairing. The same pairing instead closes into two cycles. Classical edge parity, applied to the labeled closure, gives
    h_e + sum(T_j for j≠i) ≡ 0  (mod 2).
This also holds when a new edge is parallel to an existing edge, which is kept separate by its label.

The original exterior red paths rejoin K at pairing P2. The resulting Hamilton cycles are counted by T0+T1 (including the fixed red cycle). Assume there is a green bridge of each of these kinds:
- Opposite orientation: a1b2 or b1a2. The two omitted red paths and the chosen bridge become a single exterior path between retained terminals that form an edge of P0.
- Same orientation: a1a2 or b1b2. The corresponding exterior spanning path has a terminal pair in P1.

Each such fixed exterior path can be joined to any retained Hamilton path of the appropriate endpoint pair. Thus the two extra cycle families are counted by h_e and h_f for edges e in P0 and f in P1. These families and the original exterior family are pairwise disjoint: they use respectively the chosen opposite bridge, chosen same bridge, or neither. The two congruences for those specific arcs add to
    T0 + T1 + h_e + h_f ≡ 0  (mod 2).
The sum is positive by the red cycle, hence at least two. This is the desired distinct Hamilton cycle. The closure identity works more generally whenever one can supply the described exterior two-path system and two exterior Hamilton paths in the respective alternate pairings, not necessarily literally green bridges. In this generalization the exterior paths cover every omitted vertex and meet the retained graph only at their specified terminal endpoints.

## 3. Exact fixtures

The replays independently check two 15-vertex fixtures with three complementary pentagons and no matched red interval. One uses the green natural cyclic orders on labels 0–4, 5–9, 10–14 and red order
    14,7,9,3,1,6,4,5,8,10,13,0,12,2,11.
For the dual bridge use J1=(1,6), J2=(0,12,2), matching (3,4),(5,9),(7,8),(10,11),(13,14). Its retained path-system counts (T0,T1,T2) are (1,1,4). The bridges 1–2 and 0–1 each give one further cycle by the relevant Hamilton path in K. For the odd interval method use I=(7,9,3,1,6,4,5), exposed z=1, and interior exterior w=0. The verified terminal path counts are 1,3,1, and the result has a red-attachment edge and a genuinely interior green bridge.

The separate independent replay gives a dual fixture with a different parity pattern: only one Hamilton cycle follows the original exterior pairing, and the second one is supplied by a bridge. The Lean module proves the arithmetic parity implications without untrusted computation; the full graph lifting is written. The direct Google check was unavailable; the indexed search did not identify the exact criteria, and no priority is claimed.
