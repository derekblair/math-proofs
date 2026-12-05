# All odd-degree four-port replacements reduce to splitting and a marked square

**Scope.** A complete linear parity-signature classification for arbitrary-size local odd-degree replacements of every vertex of a quartic graph, with a global parity-separation criterion for another Hamilton cycle. This is not the full Sheehan conjecture. The linear identities are exact in F2; no statement about integer multiplicities or multi-mark parity is made.

## 1. The four-port signature

Take a finite graph W with four distinguished incident halfedges (ports) labelled 0,1,2,3. On attaching one edge at each port, each vertex has odd degree. In particular a cubic four-pole is allowed. Ports can be incident to the same vertex if single-vertex path components are interpreted as joining two distinct stubs; the cap and expansion arguments count edges with their identities. For definiteness the finite replays use distinct port vertices except for conceptual two-vertex split gadgets. All graphs considered have no loops initially; artificial loops in a cap, if any, may be dropped without changing odd degrees or spanning cycles of order >=2. Parallel edges in a cap are distinguished.

Write p_ij for parity of spanning paths with ends at ports i,j (using these two stubs), q_pi for parity of spanning two-path covers with all four distinct port stubs and the stated pairing pi, and, when a physical internal edge m is marked, p^m,q^m and h^m for the analogous counts using m and for internal Hamilton cycles through m. A path cover must span W, consist of vertex-disjoint paths, and have no additional cycle. Label the three pairings 0=01|23, 1=02|13, 2=03|12.

**Unmarked classification.** For each pairing pi=ij|kl, cap W by the edges ij and kl. Every vertex then has odd degree. Thomason's parity theorem applied to the first cap edge gives

    p_ij = q_pi' + q_pi''.

Indeed a spanning cycle through that cap edge either uses just that cap and a spanning path between its ports, or uses both caps and a spanning two-path cover with one of the other pairings (the identical pairing gives two disconnected closed circuits). The second cap mark gives p_kl=p_ij. Thus the entire nine-coordinate signature is determined by the three q coordinates. Conversely every unit q vector is realized by a two-vertex cubic split: join the two vertices by an internal edge, attach the two ports in one pair of pi to the first vertex and the two ports in the other pair to the second. A two-path cover exists only with that pi; a single path uses the connector exactly when its endpoints are at opposite vertices. The three split signatures therefore span the entire allowed space (not claiming every q vector is itself realized by a single gadget). If distinct ports are required, the three independent explicit square/six-vertex examples in the replay give the same span.

**Internal mark classification.** Apply Thomason to the marked internal edge m in each capped graph. Every Hamilton cycle through m uses zero, one, or two caps. Hence

    h^m + p^m_ij + p^m_kl + q^m_pi' + q^m_pi'' = 0       (all three pi).

These three independent equations on ten coordinates give dimension seven. They are the only linear constraints, as follows.

For every unmarked unit-q split and every port a, mark its port edge, meaning restrict the local signature to configurations using that port. This multiplies p_ij by 1[a in {i,j}], leaves q unchanged, and sets h=0. Such signatures satisfy the equations. For fixed q=e_pi, the two other complementary pair partitions each have exactly one of their two p entries selected by the marked port. As a ranges over the four ports, these choices realize all four combinations: the sides of any two distinct pair partitions intersect in singletons. Taking differences yields independent pure complementary-pair vectors on the two active partitions. Vary pi to obtain all three pure complementary-pair vectors; together with the three independent q choices these span the six-dimensional space h=0.

Finally take the four-cycle 0-1-2-3-0, one port at each vertex, mark internal edge 01. Its h is 1, so this single signature completes the span. It has the following exact ten-bit vector, ordered p01,p02,p03,p12,p13,p23,q0,q1,q2,h:

    (0,0,1,1,0,1,1,0,0,1), binary mask 620 (least significant bit first).

Thus arbitrary odd-degree four-poles with an internal edge mark give exactly the span of the port-mark split signatures and **one marked square**. The direct enumeration additionally shows the same rank using only genuine internal marks of distinct-port cubic gadgets: six port relabellings of that square and one six-vertex gadget. No appeal to a large network of vertices is needed for the linear classification.

## 2. Exact global tensor reduction

Let G be a simple 4-regular host on n >= 5 vertices. Independently label the incident edges 0..3 at each vertex. A **connected spanning circuit pattern** chooses a subset S of host edges in which every vertex has degree two or four. A degree-two vertex has its unique transition, the pairing of the two chosen incident edges; a degree-four vertex chooses one of the three transition pairings. Pair transitions along the chosen edges must form one circuit (the induced graph on chosen edge identities is connected). Unlike a Hamilton cycle this circuit can visit a degree-four vertex twice. The patterns with degree two everywhere are exactly the host Hamilton cycles.

Replace every vertex by an arbitrary odd-degree four-pole and splice corresponding port stubs along the host edges. The expanded graph has odd degree everywhere. Any Hamilton cycle of the expanded graph restricts to each gadget as one spanning path or two disjoint spanning paths. It cannot have a closed local component, because it also visits all other gadgets. Conversely a local choice of the required path or path cover at every vertex realizes a unique expanded Hamilton cycle precisely when its host pattern is connected. The multiplication of local counts (with a marked local count if applicable) is exact, even with distinct parallel edge identities. Therefore the parity of expanded Hamilton cycles through an external edge e is the sum over connected patterns containing e of the products of their unmarked local signature entries. For an internal mark at v the sum uses the marked signature at v and unmarked signatures elsewhere.

The parity equations from **every possible size of independent local odd-degree replacement** and one marked edge are, by multilinearity and Section 1, exactly the span of these finite families:

1. At every vertex choose one of the three elementary two-vertex splits; mark any external host edge.
2. Replace one vertex v by the fixed square above, mark its 01 edge, and choose elementary splits at every other vertex.

The port-mark portion of any internal-mark signature is already covered by family 1, because the marked port edge is literally the external host edge at that vertex. The remaining h=1 portion is represented by family 2. Conversely both generating families are concrete odd-degree expanded graphs. This proves equality of row spaces, not just an upper bound.

In particular there are at most

    2n * 3^n + n * 3^(n-1) = (7n/3)*3^n

generating parity equations in this entire replacement method. Larger individual gadgets cannot add any independent linear parity information here. This restriction does not encompass Thomason's two-mark Hamilton-decomposition parity, mixed-degree transformations outside this model, nonlinear constraints, or arbitrary cross-gadget constructions.

## 3. A global linear separation certificate

For each connected pattern T form the bit column F(T) indexed by the generating equations. Its entry is the product of the relevant local signature evaluations, multiplied in family 1 by 1[e in S]. Local unit-split compatibility at a single traversal of complementary partition i is the two remaining split choices; a double traversal with pairing i is compatible only with split i. The square-mark entry is the fixed mask 620 above. Every generating equation gives

    XOR_{connected patterns T} F(T) = 0.

Consequently if C is a planted Hamilton cycle and F(C) is outside the F2 span of the columns of *all* patterns with at least one double visit, another host Hamilton cycle must exist. Otherwise if C were unique the displayed identity would express F(C) as their XOR. Equivalently any linear functional annihilating all doubled columns and taking value 1 on C is an explicit parity certificate: applying it to the displayed identity forces another degree-two-everywhere pattern. This certificate requires enumerating only non-Hamiltonian patterns to form the annihilator; no other host Hamilton cycle must be found to certify the conclusion. A straightforward exhaustive implementation is not claimed to be faster than enumerating Hamilton cycles.

The same sufficient test can project to any subset of generating equations. In particular label the two red incidences as 0,1 and blue as 2,3 and keep only the two split choices compatible with C, plus optionally the marked-square exceptions. This has 2n*2^n+n*2^(n-1) coordinates. Patterns with two or more double transitions of the excluded split type vanish in this projection and can be discarded. A **single fixed external mark alone** is much weaker: all its columns are subcube indicators in {0,1}^n, and the planted indicator is the constant one. The replay below shows that this constant can belong to the doubled-column span even in small graphs with explicit alternates. The failure is strictly about that restricted parity proof, not a pointed conjecture counterexample.

## 4. Verification and limitations

The local replay enumerates degree-constrained edge subsets of 81 literal cubic four-poles at orders 4,6,8,10,12: 787 valid spanning path/cycle/cover subsets, 243 unmarked cap checks and 2,772 internal marked equations across 924 physical edge marks. Rank 3 unmarked and rank 7 marked were reached already by order 6; all larger sampled signatures satisfy the same equations. The analytic dimension and spanning proofs above independently establish the general result.

The full-feature replay enumerates actual connected circuit patterns for K5, the octahedron (red cycle plus two blue triangles), and a seven-vertex red cycle plus the step-two blue cycle. It checks every generating parity equation at once by XOR and separates the planted column from all doubled columns, not using other Hamilton cycles in the rank computation. The unrestricted marked basis of seven and the compressed one-square basis yield identical doubled-column ranks. An external-only replay on K5 has rank 221 among 222 doubled columns; adding the square mark raises this to 222, demonstrating that the extra type can contribute actual independent constraints. The compressed replay extends to two eight-vertex hosts, including blue triangle+pentagon; exact counts below.

Related literature: Smith/Thomason parity, Thomason (1978) Hamilton cycles and uniquely edge-colourable graphs; a primary statement and proof context is in https://central.bac-lac.gc.ca/.item?app=Library&id=TC-OOU-30290&oclc_number=1032902633&op=pdf at the parity and C-independent domination sections. The newer degree-17 bound is Liu–Liu–Ning, https://arxiv.org/abs/2611.06985v1; it does not settle degree four. Hosted primary-literature search on 2026-12-05 for four-port parity, local cubic splits and vertex-replacement Hamilton counting found classical Smith/Thomason and related transformations; no exact priority claim follows. Full Lean formalization and independent literature review remain outstanding. This is a broad finite description of one parity proof method, not a separation proof for every quartic host.

### Global checked ranks

All ranks below are over F2 on doubled-pattern columns; the tests separately verify the XOR of all connected pattern columns is zero. A nonzero remainder of the planted column proves an alternate independently of enumerating the other single-visit patterns for the rank calculation.

| Host (blue cycles in natural red order) | connected patterns | doubled | ext-only rank | ext + square rank |
|---|---:|---:|---:|---:|
| n=5, step-two | 234 | 222 | 221 | 222 |
| n=6, two triangles | 654 | 638 | 638 | 638 |
| n=7, step-two | 1845 | 1822 | 1822 | 1822 |
| n=8, triangle + pentagon (0,2,4); (1,5,7,3,6) | 5259 | 5226 | 5226 | 5226 |
| n=8, two squares | 5193 | 5164 | 5164 | 5164 |

The five full compressed cases total 13,185 connected patterns, of which 13,072 are doubled. In every case the plant separates both before and after adding the square mark. The fully expanded seven-type tensor gives identical ranks on the first three cases. A separately implemented graph-literal replay on K5 checks all 243 split assignments and all 10 external marks each (2,430 tests), and all 405 one-square marked expansions, comparing *integer* counts of actual expanded Hamilton cycles against the pattern product counts. The summed marked counts are 11,500; every count is even and matches exactly.

**Two C-compatible splits.** Projecting down to two compatible split choices at each unmarked vertex and retaining the square term gives 21,753 connected patterns with at most one excluded double transition in three cases, including the two order-10 hard examples (the weak-domination obstruction and the two-odd-component tight-cut failure). The respective exterior-only and extended doubled ranks are (716,1695), (3147,7955), and (2480,6290). The planted column separates in all three, even using exterior marks alone jointly. An order-12 trial was interrupted before completion; no result at that order.

For a **fixed external red mark**, use only its equations and then separation proves an alternate containing this very edge, rather than an unpointed one. In the two-split restriction the constant planted column belongs to the doubled span for *every* one of 39 tested red marks over five hosts (n=5,6,8,10,10), including hosts where the combined equations succeed. In contrast, allowing **all three** elementary splits, including the split which destroys the planted cycle, separates each of 26 red marks over four hosts n=5,6,7,8. The third split, although its planted lift is zero, provides real additional cancellation equations; restricting attention to lifts preserving the plant can discard crucial information. This does not prove all red marks can be retained in general.

Direct Google on the public four-port replacement/parity query returned inaccessible; hosted index and primary statements were searched, not represented as Google. No priority or full Lean claim.
