# Seven exceptional highs leave no exceptional middle edge

This is a structural filter for the selected edge-minimal triangle-Ramsey core in the [pinned support-29 reduction](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md). The full setup is a 62-vertex K4-free graph of maximum ambient degree at most 12, with no 13-vertex set avoiding ambient triangles and lone ambient edges, and the selected minimal uncolorable core F of support 29. Assume F has six vertices of degree nine (the set E) and 23 of degree eight. We consider the remaining chamber where every exceptional vertex has three codegree-four (high) edges and no codegree-two (low) edges; codegree three is middle. This is not a result for other degree rosters, order 62 generally, or the full conjecture.

For context, the original clique-transversal problem is from [Erdős, Gallai and Tuza](https://www.maths.tcd.ie/EMIS/classics/Erdos/cit/pdf/76605063.pdf), and the [dated Palomar partial result](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-29-000001) does not settle order 62. The catalogue was read only. The previously closed four-exception support-29 profiles in [PR #179](https://github.com/derekblair/math-proofs/pull/179) are separate.

## Chart facts and the small high graph

The [pinned atlas and six-exception reduction](https://github.com/derekblair/math-proofs/blob/57e1b4b94c1fde28b0fac4391cf6d119979fdf4b/research/erdos151-support29-excess6-six9-r2/PROOF.md) give seven possible ordinary link charts. Every high-bearing ordinary chart has two high slots, with exactly two common low slots; the two high slots are nonadjacent and their neighbor union includes all the other slots. Every ordinary chart lacks an induced K2,3 on middle slots. There is one exceptional h3 chart. Its high slots are independent; write them as (left,central,right). Across the six middle slots, the high-neighborhood traces in this order are
```
{left}, {left,central}, {left,central,right}, {left,central,right},
{central,right}, {right}.
```
In particular the two extreme high slots have exactly two common middle slots. All the listed facts are checked independently in the portable exact control from the literal rows.

Let H be the graph of high edges induced on E. It has degree at most three, is triangle-free, and is [K2,3-free by the prior six-exception argument](https://github.com/derekblair/math-proofs/blob/57e1b4b94c1fde28b0fac4391cf6d119979fdf4b/research/erdos151-support29-excess6-six9-r2/R0-K23.md). Furthermore, endpoints of an H-path of length two are nonadjacent in F because they would be adjacent high slots at its central vertex. The exact fifteen-bit check shows there are no H with eight or more edges, and there are exactly two seven-edge unlabelled choices:
```
bipartite:    01,02,03,14,15,24,35
nonbipartite: 01,02,03,14,24,35,45.
```
In the nonbipartite choice every nonedge has H-distance two, so F[E] is exactly H. In the bipartite choice the only possible additional F-edges are 25 and 34, both necessarily middle. These two possibilities are exchanged by an automorphism of H.

## Suppose a middle edge exists in the bipartite choice

Assume 25 is present. For i=0,1 let W_i denote the two exceptional-link middle slots adjacent to all three highs of i. Every vertex in W_i is ordinary: 0 and 1 already have all three of their highs in E, and each of their remaining exceptional nonneighbors is at H-distance two. Every incidence between a W_i vertex and the exceptional closed H-star of i is middle. It is not low since exceptions have no lows. To see that it is not high at a neighbor b of i, note that the high slots b has toward i and a putative W_i vertex are already adjacent by the middle edge of i to that W_i vertex.

No w in W_1 can be adjacent to 2. If it were, then this incidence too is middle, as 2 sees 0 by a high edge and 0 already sees w. Its own ordinary link would have the induced K2,3 on five middle slots with shores {1,2} and {0,4,5}. The two shore sets are independent by H-distance two, and all six crossing edges exist (using mid 25). Similarly no w in W_0 is adjacent to 5. If 34 were also present, the same argument would forbid W_1 seeing 3. But among middle slots of the 0 chart, at most one sees high 1 and neither of the other highs, and W_1 has two such slots. Therefore **at most one of 25 and 34 is present**.

At 0 the chart must allow two middle slots which see high 1 but do not see high 2. The displayed trace list allows this only when high 3 is central. Symmetrically the central high at 1 is 4. In these orientations W_1 occupies exactly the singleton {1} and paired {1,3} traces in the link of 0, and W_0 occupies exactly the singleton {0} and paired {0,4} traces in the link of 1.

There is no triangle in F[E] (the possible extra middle edges both cross the bipartition). The middle edge 25 therefore has three common neighbors outside E. Let p2 be 2's unique ordinary high neighbor, and p5 analogously. At 2, its middle slot 5 is not adjacent to either exceptional high 0 or 4, by H-distance two. Every middle slot at 2 sees some high, so 5 sees p2. Symmetrically 2 sees p5. Thus p2 and p5 are among the three common neighbors; they are distinct since if equal that ordinary vertex would have the adjacent high slots 2 and 5. Edges p2–5 and p5–2 are middle (not low at an exceptional end, and again ordinary high slots are independent). The third common neighbor is middle to both endpoints, since p2 and p5 are their only ordinary high neighbors. **Do not** impose three middle-middle common witnesses on a middle exceptional edge.

## The two distinct middle-middle common witnesses

Every common neighbor of an exceptional high edge must be middle to both ends. A low incidence at an exceptional endpoint is impossible; a high incidence would put two adjacent high slots at that endpoint.

Because both possible extra middle edges cannot coexist, exceptional vertex 3 has six ordinary middle neighbors and no exceptional middle neighbor. Four of those ordinary middle neighbors see 0 (common neighbors of high 03), and four see 5 (common neighbors of high 35). Hence at least two see both. In the link of 0, the four middle witnesses of high 3 are exactly the two W_0 vertices and the paired slots with traces {1,3} and {2,3}, since high 3 is central. Neither W_0 vertex sees 5, so **both paired slots see 5**. Let u be the {2,3} slot; it sees 0 and 2 by its placement, and 5 as just proved. The edges u–2 and u–5 are middle, respectively by high-edge witnesses 02 and 35.

Symmetrically, exceptional vertex 4 has six ordinary middle neighbors, with four seeing 1 (on high 14) and four seeing 2 (on high 24). At least two see both, and neither W_1 vertex sees 2. At 1 the paired slots {0,4} and {4,5} are therefore both adjacent to 2. Let v be the {4,5} slot. It sees 2 and 5 by middle edges (on high 24 and 15), but **does not see 0** by its exact trace in the link of 1.

Thus u and v are distinct both-middle common witnesses of the middle edge 25. But the distinct p2 and p5 constructed above are already two other common witnesses, each high to an endpoint. This forces at least four common neighbors of a middle (codegree-three) edge, contradiction.

By symmetry 34 is impossible too. Consequently under the all-three-high six-exception assumptions, if H has seven edges then F[E] is exactly one of the two displayed high graphs: **there are no exceptional middle edges**, and exceptional lows were already impossible. This does not exclude a bare-high orbit or a smaller high-edge count. No end-to-end Lean claim.

## Replay

`python3 control.py` uses the standard library only. It checks the small high-graph orbit roster, potential middle pairs, and every literal local chart fact used above; it does not search the core or claim that accepted orbit shapes extend.
