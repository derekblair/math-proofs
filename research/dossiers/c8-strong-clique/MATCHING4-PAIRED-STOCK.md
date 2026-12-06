# Matching size four: a paired-stock upper proof

Let H be a strong clique in a finite simple C8-free graph G of maximum degree at most Delta. Assume a largest matching in H has four edges. Then H has at most 23 edges at Delta=6, and at most 7Delta-21 for Delta≥7. The bound was already obtained in the exact degree profile; this alternate proof replaces exterior multiplicity search with one pairing inequality and a much smaller finite check. The generic pairing inequality passed Lean separately. The whole size-four proof is not yet formalized in Lean.

## Paired stocks

Take an actual maximum matching M and write S for its eight endpoints. Every H-edge meets S, or else M could be enlarged. Let z be the number of ambient edges inside S that are strong to all four matched edges, so the number of H-edges inside S is at most z.

For an exterior vertex x, let A(x) be its full ambient contact set in S and let P(A) contain the roots in A at which a true H-edge would be strong to all four matched edges. The true root set of x is a subset of P(A(x)). A possible A has at most Delta contacts, none to saturated rows, and no pair of contacts joined by a simple six-edge path in G[S]. The last condition follows by closing that path through x to obtain an eight-cycle.

For a family of admitted ambient contact types, give root i stock r_i=Delta-deg_{G[S]}(i) if i occurs in at least one P(A), and zero otherwise. If opposite endpoints a,b of one matched edge have true exterior edges ax and by with x≠y, those edges replace ab and enlarge M. Thus, when both endpoints have exterior edges, each has exactly one and they share their exterior endpoint. There must then be an admitted type whose P(A) contains both endpoints. The total exterior stock at the matched pair is at most max(r_a,r_b,c), where c=2 if such a type exists and c=0 if not. Add these four paired stocks to z.

## Hairy matching support, without enumeration

In the hairy-K4 chart the support is a core clique on c_i and private matched leaves l_i. Its interior has ten ambient edges and each core already has four interior neighbors. Suppose a leaf l_i has at least three true exterior neighbors. If one of them, x, sees another chosen leaf l_j, then any other l_i-petal y seeing a core c_k with k≠j gives the eight-cycle l_i,x,l_j,c_j,c_a,c_b,c_k,y,l_i, where c_j,c_a,c_b,c_k is a spanning core path. Consequently every other petal avoids all cores except possibly c_j. To be strong to each matched edge with index different from i,j, it must see that edge's leaf. Choose the two remaining indices k,l and distinct other petals y,z. The cycle y,l_k,c_k,c_j,c_l,l_l,z,l_i,y is another eight-cycle, a contradiction.

Thus each petal of a leaf with at least three petals sees no other chosen leaf; by strong adjacency to the other matched spokes it sees every other core. Its leaf stock is at most Delta-4 because all those petals consume neighbors of any one other core. A leaf with at most two petals already has this bound when Delta≥6. The core's own true exterior stock is also at most Delta-4. The paired-stock inequality bounds the total by 10+4(Delta-4)=4Delta-6.

More generally, the same argument works on a hairy K_k matching support for k≥4, whenever this support can occur in a C8-free host. In the first cycle choose any two additional cores, and in the second any two indices different from i,j. The resulting bound is binom(k,2)+k+k max(2,Delta-k), which is kDelta-binom(k,2) at Delta≥k+2. This structural argument is not yet a Lean theorem.

## Exact finite replay

For Delta≥11 the elementary maximum-matching estimate 4Delta+10 is enough. At caps 6–10 the complete ambient bank has 2,637 charts and 13,004 feasible chart/cap cases. The direct paired inequality decides 12,968; one uses a direct integer dual and three use the hairy proof above.

In a remaining chart, two distinct observed contact types are compatible only if their two exterior vertices with those contacts do not already create an eight-cycle. Any set of actual exterior types is therefore contained in one maximal clique of the compatibility graph, regardless of the edges among exterior vertices. The replay enumerates its maximal cliques. The paired inequality covers 2,460 of 2,471 domains in 32 chart/cap cases. Ten domains use an integer weight inequality on contacts and a one-time deficit for any type whose repetition already creates an eight-cycle. Its safety follows by charging at most once for that type. In the final domain (chart 286, cap six), all observed types are singleton true contacts. Two nonadjacent active roots force a bridge between their distinct exterior vertices. The checked five-edge support path between the roots, two spokes and that bridge would form C8. Thus the active roots form a clique in the support, and its weighted stock gives the needed bound.

Run `bash matching-support/replay.sh --matching-four-simplified`. This regenerates the 15 minimal matching skeletons and the 2,637 ambient completions before testing the counts above. No LP, rational optimizer, or search over exterior multiplicities is needed.
