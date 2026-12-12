# Sharp C12-free strong-clique bound from degree cap 28

The sharp maximum 11Δ−55 holds for every Δ≥28. Hairy K11 gives the lower bound. The [weighted core proof](LARGE-DEGREE.md) supplies the matching classification and the weighted catalogue. The cap-28 improvement uses a new orientation and a complete replay for the remaining light-row cases.

## Orienting the shallow pairs

Use P,L,Y,O,m,q,a,b,l,α as defined in [the cap-31 proof](LARGE-DEGREE.md). Let R be the set of q+b matched-pair indices whose primary has at least two true exterior neighbors. First choose the primaries for those indices by exterior degree. Orient every other pair by larger true exterior degree, breaking ties by choosing the endpoint with more selected neighbors among {y_j : j∈R} as its primary. For one such pair i, let A_i and B_i be the respective sets of R-indices whose y_j meets x_i or y_i by a selected edge.

A_i and B_i cannot contain distinct indices j,k respectively. Otherwise replace the three matching edges i,j,k by x_i–y_j, y_i–y_k, and one true exterior spoke from each of x_j and x_k. Their exterior neighbors can be distinct because both choices have size at least two. When exterior degrees in pair i tie, |A_i|≥|B_i| by orientation, so B_i is empty or a singleton (if nonempty, both sets consist of the same index). When they differ, x_i has an exterior spoke and y_i does not. Any edge from y_i to a y_j with j∈R would allow a direct augmentation with distinct exterior spokes from x_i and x_j. Thus again |B_i|≤1. The earlier Y–Y allowance for these a pairs can be decreased by a·max(0,q+b−1). That saving involves only Y–Y positions, so it is disjoint from the prior L–Y weighted-path loss and all extra L–Y losses below.

## Excluding the residual rows

For each heavy core catalogue member, apply the earlier count qΔ+R−e_G(P)−a·max(0,q+b−1). For the L–Y allowance first subtract l(q−α), where α is the independence number of the heavy path-eight relation. If the result already meets the target, the row is closed. Otherwise all cases have m=11 and q≤8. Compute how many absent L–Y edges would close that row. If the core appears in several such rows, it suffices to use the greatest required absence count. The remaining scope is L of size 11−q and the 11 matched secondary vertices Y.

Enumerate every sorted light-row deficit vector d on the 11 columns of Y, with sum less than the required absence count. The ordering of the deficits makes no assumptions about the actual graph or which light pairs were shallow. The following checks rule out every vector.

1. If l≥6, try all cyclic orders of the six least-deficient rows. For two consecutive rows x,z, their common Y-neighbor set has size at least 11−d_x−d_z. If the six bounds, sorted, satisfy L_i≥i, choose six distinct Y vertices to obtain C12. This closes every vector for q≤4 and many at q=5.
2. Test which distinct heavy endpoints in P admit a simple path of weight 2, 4, 6 or 8. For such a path of weight w, set s=(10−w)/2. To close the cycle use an outside path of length 2s+2 through s distinct light rows between the two matched secondary endpoints. Before checking heavy column masks, an ordered s-row sequence gives a sufficient relation between its first and last rows if the s−1 common-neighbor bounds 9−d_x−d_z for consecutive rows satisfy the same sorted criterion. The minus two excludes the chosen heavy secondary endpoints.
3. Exhaust all incidence masks between the q designated heavy secondary columns and the l light rows. Prune any masks whose two occupied columns hit a sufficient relation and therefore give C12. Also prune if the row deficit would become negative or could no longer be spent across the unassigned columns. If all heavy columns are fixed, let e_x be the unspent deficit of row x. For each potential sequence and fixed pair of endpoint columns, the common-neighbor lower bound of consecutive rows x,z is the exactly known count of common heavy columns excluding the two endpoints, plus max(0,11−q−e_x−e_z) for the unassigned nonheavy columns. The sorted lower bounds certify C12 if they admit distinct choices. The fixed columns need no exact information on the remaining light-secondary incidence.

Any weighted path used in these tests takes its subdivision vertices outside V(M). The light rows and the Y columns are inside V(M) and disjoint from P, so joining the lifted path and the outside path creates a simple C12. Zero complete compatible contact assignments remain. At the end of the coarse check there was one cap-28 pattern. It had q=6, all five light row deficits four, and only two occupied heavy columns. Their primaries are nonadjacent. Each light row is complete to the five nonheavy secondary columns, giving the needed outside path of length ten. The final stronger mask check handles it directly.

The completed replay covers 40,212 deficit vectors, of which 6,010 use the contact solver. The solver explores 154,125 search nodes and accepts zero. The counts refer to weighted-core/deficit combinations after grouping multiple arithmetic rows using the same core, not nonisomorphic host graphs. The bound persists above 28 because each small-core slope q is less than 11.


Run `node check_degree28.js` and compare the exact log. The proof does
not rely on a solver. The hairy K11 attainment is
[Lean-verified](C12HairyElevenWitness.lean); the upper proof is paper with
exact replay. Neither cap 27 nor the best threshold is claimed here.
