# Balanced pairs for two sparse four-outsider height-two patterns

**Status:** written finite reduction plus exact author computation. No independent pinned replay, Lean, novelty or merge claim.

## Statement

A finite poset that partitions into a chain A and an induced four-element poset Q has a 1/3-balanced pair in either of these cases:
* Q consists of one two-element chain and two isolated elements.
* Q consists of two incomparable maximal elements above one common minimum and one isolated element, or the order dual.

An isolated element here is isolated in Q, not necessarily in the full poset. A pair is balanced if either ordering has probability between 1/3 and 2/3 inclusive in a uniform linear extension.

## Finite cutoffs

For each outsider y write g_y for the number of A-elements before y, and [l_y,u_y] for its legal range. These endpoints count the numbers of predecessors and successors in A as usual: l_y=|A∩↓y|, u_y=|A|−|A∩↑y|. Write L_y=u_y−l_y. Comparable outsiders y<z have l_y≤l_z and u_y≤u_z. Each threshold except the extreme sentinels is an A/outsider comparison. Without a balanced pair, the CDF jumps from strictly below 1/3 to strictly above 2/3 at a majority gap, an atom of mass strictly above 1/3.

Condition on a uniformly selected original extension with y deleted. Conditional on the deleted extension, y is uniform over its legal slots. The distribution of the deleted extension itself need not be uniform; all the bounds below hold pointwise or on a stated measurable event in this distribution. Any other outsider adds at most one slot to its own gap. A compulsory predecessor or successor clips that end of the feasible interval and contributes no extra slot. At a candidate gap t with at most c slots there and at least t−l earlier slots, the atom is bounded by c/(c+t−l); the corresponding right-end bound is its dual.

For an isolated outsider in Q, all L+1 chain gaps are feasible in every deletion fiber, even if other outsiders occupy them. At most three extra slots can fall in a particular gap, so its probability is at most 4/(L+4). No balanced pair therefore implies L≤7.

**One edge.** For its lower endpoint q, only the two nonpartner outsiders can contribute extra slots; t_q≤l_q+5. Its upper endpoint z has t_z≥u_z−5 by duality. On the event g_z≥t_z (probability >2/3), the feasible q interval reaches at least u_q−5 because u_q≤u_z. In each such deletion fiber at most eight slots give g_q≤t_q, while at least L_q−10 are later. If L_q≥18, early has conditional probability at most 1/2 there and unconditional probability strictly below 2/3, contradiction. Duality gives both spans ≤17, and the isolated spans are ≤7.

**V plus isolate.** Reflect the V so a leaf z is minimal and has sole successor q, the maximal hub. The two other outsiders give z at most three slots per gap, so t_z≤l_z+5. At the hub there are two compulsory predecessors and only the isolate may add a slot; therefore t_q≥u_q−3. On the >2/3 event g_q≥t_q the feasible z interval reaches at least u_z−3. Early slots are at most eight and late slots at least L_z−8. If L_z≥16 this gives the same contradiction. Both leaves have L≤15.

Return to the original V. Each leaf then has g_z≥l_z≥u_q−15 in every original or q-deleted extension. Hub q has only one extra slot per gap from the isolate, so t_q≤l_q+3. If L_q≥21 its feasible gaps always reach u_q−15, giving at most five early and at least L_q−18≥3 late slots. Thus its early probability is at most 5/8, contradiction. The hub has L≤20, leaves L≤15, isolate L≤7.

Every A-element comparable to all outsiders is universal. Deleting it preserves all other pair probabilities because each extension has exactly one reinsertion, and Q remains induced. After removing these, |A|≤ΣL_y. The finite upper bounds are therefore 52 and 61 total vertices respectively.

## Normalized interval census

Use an isolated outsider as origin, so its interval is [0,s] with 0≤s≤7. Translation leaves all gap counting unchanged; negative coordinates are permitted. Every other interval overlaps [0,s] because the anchor is incomparable with all three outsiders. Therefore an interval with width bound W has l∈[−W,s] and u∈[max(0,l),l+W]; the code enumerates exactly these. Comparable pairs have monotone endpoints; incomparable pairs overlap. Per mode the loops enforce these pair conditions, sorting the two isolated interval types in the edge case and the two leaf types in V mode (ties retained). This does not discard any poset: those swaps are Q-automorphisms. All generated profiles can be translated so min(l_y)=0 and realized with |A|=max(u_y)−min(l_y). A path through A from one outsider to another forces disjoint intervals, and comparable steps make endpoints monotone, so these conditions suffice to realize the specified Q and chain comparisons.

Fix an outsider order σ that respects Q. A linear extension is uniquely determined by σ and a weakly increasing tuple of four gaps in it; equal gaps permit all compatible σ and so are correctly weighted. Tighten lower endpoints forward and upper endpoints backward without changing feasible tuples. In inclusion-exclusion for adjacent inversions g_i>g_(i+1), a run [i,j] of selected inversion positions forces a descending block. All those values lie in [l_j,u_i] because the tightened lower and upper endpoints are nondecreasing, and conversely choosing any j−i+1 distinct values from that interval and placing them in decreasing order suffices. Different blocks of selected inversions are independent. The eight terms in the implementation range over all subsets of the three adjacent violations, with sign (−1)^(number of selected violations).

Let E be the sum over allowed σ. To test outsider/outsider pairs, accumulate the orders giving the orientation. To test whether an outsider precedes a particular chain element, clip its upper gap, recount, and use monotonicity to binary-search the first crossing of E/3. Feasible thresholds use E≤3F≤2E, inclusively. The maximal gap sentinel gives F=E and never passes. For these normalized profiles all interval endpoints lie between −20 and 27, so the precomputed binomial table and int64 arithmetic have ample margin. Before each mode the checker also exhaustively compares its ordered-interval formula against literal recursion over four interval types on gaps −2 through 2, for every allowed σ.

## Replay

    g++ -O3 -std=c++17 -Wall -Wextra -Werror sparse-census.cpp -o /tmp/sparse-census
    /tmp/sparse-census edge
    /tmp/sparse-census vee

Expected results, in columns profiles, balanced outsider pair, balanced chain/outsider pair, unresolved:

    edge   3944214  3323068   621146 0
    vee   10259056  7873175  2385881 0

Eight shards per mode; 607,500 and 405,000 independent-formula literal controls respectively. Source SHA-256 524cc5463d5f568c07910c2db6e5f4fe4b9e6bb47f5647d26916d6f699c9833e, edge.log bb49e143cdb334023184c7d366e01ac9936d38b9a87d5634afb1ae6a1abc82a2, vee.log 7fb1355221698045517efd4c0ff97ccc553f2239726370d96ea96b045c5b3380.

## Boundaries

The sparse profile census is distinct from the disjoint-2+2 result (#346), the four-element star (#347), and the team's separate N and K₂,₂ checks. These two cases do not by themselves settle every height-two outsider pattern or all co-height four. The analytic reductions use the same conditional insertion principle that underlies #346 and #347; the inclusion-exclusion counter is based on the method used in #346. A December 8 search on balanced pairs for a chain plus four elements, sparse height-two complements, and split/co-height classes did not identify an exact prior statement; this is not established priority. The [Chan–Pak survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf) and [Aires–Kahn](https://arxiv.org/abs/2510.26134) are context. Recent claims about [split posets](https://mathematics.distributed.systems/problems/open-poset-one-third-two-thirds.html) and [Gold certificates](https://zenodo.org/records/23933091) are separate, and this checker does not depend on either.
