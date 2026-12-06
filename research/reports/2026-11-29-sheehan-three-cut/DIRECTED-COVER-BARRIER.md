# An arbitrary-girth, four-connected obstruction to coherent 2-factor orientation

**Theorem.** For every k≥2 and every prescribed girth g, there is a finite simple **4-vertex-connected quartic graph** G with a specified Hamilton cycle C and a complementary 2-factor F of exactly k odd cycles, such that:

* G has at least two distinct *undirected* Hamilton cycles;
* orient C in either cyclic direction, and independently orient each whole component of F in either direction;
* for **every one** of these choices, the resulting 2-in/2-out digraph has exactly two directed cycle covers: C and F. In particular it has **exactly one directed Hamilton cycle** (C).

The obstruction persists at arbitrarily large orders and girths. It is a counterexample to the strategy of finding a second Hamilton cycle by independently orienting the whole complementary cycles while keeping the planted cycle coherent. It is **not** a counterexample to Sheehan's conjecture. An alternate undirected cycle must traverse red segments in opposing directions or traverse at least one blue component in opposing directions, under any orientation of the alternate cycle.

## 1. Exact characterization of coherent directed covers

Write r for the cyclic red successor permutation and b for the oriented blue successor permutation, and define σ=r⁻¹b (composition from right to left). A choice at each vertex between its red and blue outgoing arc is encoded by S, the vertices taking blue. Its successor function is r composed with the map that uses σ on S and identity elsewhere. This is injective if and only if σ(S)=S: if x∈S but σ(x)∉S then x and σ(x) choose the same image, while invariance makes the restricted and complementary images disjoint. Thus S must be a union of σ-cycles. There are exactly 2^(number of σ-cycles) directed covers. If σ has one cycle, the two covers are precisely r and b. More generally the mixed permutation is rσ_S, with σ_S equal to σ on S and the identity elsewhere.

A simple obstruction with two odd components is C10 squared: label vertices modulo 10, red edges ±1, blue edges ±2, the latter between even or odd sites. If both blue orientations are +2, σ is the increment +1; if both are −2, σ is −3, again a ten-cycle. With opposite orientations, σ changes parity each step and σ² is the decrement −2 in each parity class, a five-cycle; hence σ is again a ten-cycle. Reversing the red orientation is covered by reversing the whole digraph and flipping all blue orientations, a bijection of covers.

The graph is 4-vertex-connected. Deleting at most three vertices from the red cycle leaves consecutive surviving segments; a gap of one deleted site is bridged by a blue ±2 edge. Disconnecting the remaining graph would require at least two gaps each containing at least two deleted sites, impossible. It has another undirected Hamilton cycle 0,2,1,3,4,5,6,7,8,9,0, distinct from red. This alternate is not coherently directed.

## 2. A local expansion adds independent odd blue components

Replace a vertex v by new vertices 0,…,7 (with globally fresh labels). Replace the red passage through v by the red path 0,1,…,7. Replace the passage through v in its blue cycle by the blue path (3,0,5), and add the blue 5-cycle (1,6,4,2,7). Red/blue edges are disjoint inside the patch, and the four boundary attachments are at distinct vertices 0,7,3,5. The four external neighbors of v were distinct. Thus the expanded graph remains simple, quartic, with a red Hamilton cycle. The old blue cycle increases its length by 2, and exactly one new odd blue cycle is created. The number of blue components increases by 1.

**Permutation transfer:** Let a be the red predecessor of v, c the red successor of v, p the blue predecessor of v, q its blue successor, and let w=b⁻¹(c), d=r⁻¹(q), all in the old graph. In σ there are transitions p→a and w→v→d. Here w≠p and both are outside v (red and blue successors of v differ). It is possible for one of p,w,a,d to equal another of these external labels; the transition replacement below still acts on the corresponding arcs, not on distinctness assumptions about the labels. Outside these transitions the permutation is unchanged.

For the new patch, the incoming σ step from p reaches the red predecessor of the first vertex of the chosen blue path (or exits directly to a if that vertex is 0); the incoming step from w reaches red terminal 7. Each local vertex x moves via its oriented blue successor y and then to the red predecessor of y. If y=0 it exits to a; if x is the last vertex of the blue path it exits to d. The precise two local chains for all four orientations of the blue path and new blue cycle are:

| Blue path | New cycle | Chain from p to a (internal vertices) | Chain from w to d |
|---|---|---|---|
| forward | forward | 2,6,3 | 7,0,4,1,5 |
| reverse | forward | 4,1,5 | 7,0,2,6,3 |
| forward | reverse | 2,3 | 7,1,6,0,4,5 |
| reverse | reverse | 4,5 | 7,1,6,0,2,3 |

In each row these two chains are disjoint and cover all eight vertices. Therefore the patch merely subdivides the indicated old transitions (replacing the old single vertex v), with no internal σ-cycle. The number of σ-cycles is preserved for every orientation of the old blue cycles and every independent new orientation. In particular transitivity survives.

**Connectivity transfer:** The patch has, from every internal vertex, four paths to the four distinct ports, pairwise internally disjoint and sharing only their start. Explicit paths are checked in Lean. Consequently after deleting d≤3 patch vertices, every component of the remaining patch contains at least 4−d distinct undeleted ports: take a surviving vertex in that component; at most d of its disjoint paths are hit. Suppose at most three vertices of the expanded graph are deleted, d inside the patch and s outside. If d≥1, the exterior is connected because in the original 4-connected graph we removed v and at most s≤2 other vertices. Each remaining patch component has ≥4−d>s surviving ports, so at least one connects to an undeleted external neighbor. If d=0, the patch is connected; every component of the exterior attaches at an undeleted neighbor of v, since the original graph minus the s outside deletions is connected. Thus the expanded graph is 4-vertex-connected.

Iterate from C10 squared until the desired number k of blue cycles is obtained. To retain the explicit alternate undirected Hamilton cycle, perform the expansion at a vertex whose two incident red edges are used by the alternate (for C10 squared one may start with vertex 6); the alternate lifts by the same red passage through the patch. For later expansions use an internal vertex of that red passage. The difference between the two undirected cycles is never lost.

This already gives examples with k arbitrary, all blue cycles odd, 4-connectivity, and no coherent directed alternate.

## 3. A general covering theorem preserves the entire directed switching spectrum

Let G be any simple 4-connected quartic graph of at least ten vertices with a red Hamilton cycle C and blue complementary 2-factor F (not necessarily all odd). For each coherent blue orientation define σ as before. Given any integer target girth g, there is a finite **odd-sheeted regular cover** of G with these properties:

1. the cover is simple, quartic, 4-vertex-connected, of girth at least g;
2. C lifts to one Hamilton cycle; every blue component lifts to one cycle of the same length parity;
3. every specified blue orientation lifts, naturally, to the corresponding orientation of the lifted components, exhausting their coherent orientations;
4. for every orientation, each σ-cycle lifts to exactly one cycle, and the map that sends every directed cover to its full lift is a **bijection** onto coherent directed covers of the lifted graph, preserving the exact number of cycles in each directed cover;
5. each undirected Hamilton cycle of G lifts to a Hamilton cycle. Distinct base cycles stay distinct (the edge projection recovers the base cycle); new undirected cycles in the cover are not excluded.

Here is a constructive existence proof. Fix an arbitrary orientation of every undirected edge, enumerate the edges e_0,…,e_(m−1), and assign signed integer voltage 2^i to the oriented edge e_i, the opposite sign to its reversal. Choose an odd prime p>2^m. Every nonempty signed sum of **distinct** edge variables with coefficients ±1 is nonzero modulo p: the largest selected power exceeds the sum of all lesser ones, and the absolute total is less than p. Equivalently, a zero signed binary list must have first digit zero by parity and then recurse; the kernel checks this and the modulus bound. Use the cyclic voltage lift with vertex set V×Z/pZ and edge (u,s)~(v,s+w(u,v)) for every oriented base edge. The base is simple, and this is a simple degree-preserving cover.

For an oriented cycle of a permutation using voltage increments, after one lap the fiber is translated by its net voltage; if nonzero modulo the prime p, the translation has order p. Consequently the lift of that permutation cycle is a single cycle of length multiplied by p. Every simple directed/undirected cycle has a nonzero net voltage by the signed-weight choice, including C, each blue component and every undirected Hamilton cycle.

For σ=r⁻¹b, its step is an oriented blue edge followed by a reversed red edge. The lifted composition is exactly the voltage lift of that permutation with these two-edge increments. Around any σ-cycle each blue edge used is distinct (starting vertices are distinct); each red edge used is distinct (blue successor vertices are distinct). Red and blue edge sets are disjoint, so the net is a nonempty signed sum of distinct edge variables. Thus every σ-cycle lifts to one cycle, **simultaneously for all orientations**. A mixed cover in the lift must select entire lifted σ-cycles, and these are exactly the preimages of the corresponding base σ-cycles. This yields the claimed bijection. The lift of each mixed cover component remains a single cycle because it was a directed simple cycle in the base, using each undirected edge at most once; a two-cycle using both orientations of the same edge is impossible in a coherent edge orientation. Hence the number of constituent cycles is preserved.

**Girth:** Any simple cycle of length ≤ girth(G) in the lift projects to a cyclically nonbacktracking closed walk of that length in G, by the local bijection of a cover. If it repeats a base vertex internally, a proper closed subwalk contains a shorter simple cycle (no immediate edge reversal), contradicting base girth. It therefore projects to a simple cycle of the same length. But every simple cycle has nonzero net voltage, so its lifted walk cannot close after one lap. This proves strict girth increase. Iteration gives arbitrary girth.

**4-connectivity:** Let X be any set of ≤3 lifted vertices and S their base projections. G−S is connected by 4-connectivity. Also it contains a cycle: removing s≤3 vertices removes at most 4s edges, leaving ≥2n−4s edges and n−s vertices, and n≥10 implies 2n−4s≥n−s. A simple cycle in G−S has nonzero voltage, so the lift of G−S is connected. To see this directly, walk from a base root to the cycle, traverse that cycle repeatedly to produce every sheet shift, and use lifts of paths from the root to all base vertices. The whole connected lift of G−S remains after deleting X. Each surviving lifted vertex over S has a neighbor over V\S, because every base vertex has at least 4−(|S|−1)≥2 such neighbors and none of the latter fibers is touched. The remaining lift is therefore connected. This argument works after each iteration.

Combining section 2 with this covering theorem proves the arbitrary-girth obstruction in the headline, with arbitrary k and all odd blue components. Every graph still has the explicitly retained undirected alternate; we have not found a uniquely Hamiltonian quartic graph.

## 4. Smaller concrete high-girth examples and reproducible checks

A girth-five 4-connected base on 20 vertices has red cycle 0,…,19 and odd blue cycles

    (5,18,13,7,2,15,10)
    (6,0,14,4,8,19,11,3,17,9,1,12,16).

All four σ permutations are twenty-cycles. The replay finds an undirected alternate by literal Hamilton DFS avoiding a red edge. An independent 18-vertex expansion, again adding one odd cycle, has red path 0,…,17, blue path

    (7,12,3,17,10,5,13,0,16,6,2,14,9)

and blue cycle (15,11,1,8,4). Its internal girth is five; exhaustive deletion of ≤3 patch vertices checks each residual component has ≥4−d distinct surviving ports. All four orientation transfer paths are verified by the replay. In any simple graph, expanding a vertex into a patch with distinct ports preserves girth at least the minimum of the base and patch girths: any cycle not entirely within a patch has a path through the exterior between two distinct external neighbors, which together with the original vertex gives a simple base cycle, and it uses at least one patch edge if it enters the patch. Thus this base and patch give a smaller practical family of girth at least five.

A 17-sheet cyclic lift of the 20-vertex base implements the general proof without enormous signed-power weights. The exact deterministic replay searches random modular vectors with a fixed seed, checks all 54 base girth-five cycles, all four σ cycles, red/blue/alternate voltages, and nontrivial voltage in each of 1,351 connected residual graphs after deleting up to three base vertices. It builds the literal 340-vertex graph, checks all four lifted σ permutations are single cycles, and verifies girth six and the two undirected Hamilton cycles. This is a finite practical instance, not the argument for arbitrary girth.

## Verification, related literature and limitations

* [DirectedCoverBarrier.lean](DirectedCoverBarrier.lean) verifies the general injection / invariant-choice criterion, the transitive case's two choices, nonzero signed binary sums modulo a larger modulus, integer voltage accumulation on a closed orbit, coprime modular-multiple injectivity, and the axiom-free eight-vertex patch traces and four-port disjoint-path witnesses plus four base orientations. Lean 4.36 kernel, no sorry/native_decide, only ordinary axioms as printed. The covering graph, connectivity and girth assembly are written graph proofs, not fully formalized end-to-end in Lean.
* [directed-cover-barrier-replay.cjs](directed-cover-barrier-replay.cjs) independently checks 1,020 coherent orientations and 90,490 ≤3-vertex deletions over base/expansions (orders 10–59, 2–9 odd blue cycles); 60 orientations and 95,827 deletion checks for orders 20,37,54,71 with girth five; 93 and 988 patch deletion cases; and the exact 340-vertex cover above. It checks actual undirected alternate walks and graph degrees. No claim of efficient general Hamilton-cycle search is based on the proof.
* Voltage graphs and the lap-voltage propagation are classical [Gross–Tucker's covering-graph framework](https://doi.org/10.1016/j.disc.2014.04.023); the new application here is preserving the **simultaneous all-orientation switch spectrum**, plus odd-cycle insertion and finite residual-graph connectivity, as a barrier for the full [Sheehan problem](https://lefttosolve.com/p/LovaszPlummerConjecture.sheehan_conjecture). Related classical Hamilton pair parity: [Thomason 1978](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf). [Brinkmann–De Pauw 2024](https://arxiv.org/abs/2304.08946) use different seed gadgets for uniqueness and prove 3-connectivity equivalence; our patch does not preserve uniqueness of undirected Hamilton cycles. Public web-index searches for coherent red/blue orientation, directed cycle covers, Sheehan and voltage lifts did not establish priority. No priority claim, no full conjecture resolution.

The right conclusion is that the proof of Sheehan, if sought via directed 2-factor orientations, needs genuinely noncoherent modifications or another argument. Arbitrarily many odd complementary cycles, even together with arbitrary girth and maximal vertex connectivity, do not force a second coherent directed Hamilton cycle.

Further obstruction: [fixed orientation single-blue flip](SINGLE-BLUE-FLIP.md).
