# A sharp budgeted complexity boundary at eight-edge switches

For prescribed vertex-disjoint alternating switches around a planted Hamilton cycle, allow some switches to be mandatory and bound the number of optional switches. The [grouped-switch determinant](GROUPED-SWITCH-DETERMINANT.md) solves this decision problem in randomized polynomial time for optional switches of length at most six. **Allowing length eight makes the budgeted decision NP-complete**, even when all required switches are squares, optional costs are one, every switch is consistently directed around the planted rim, and the host is simple bipartite and quartic.

The budget and mandatory switches are part of this theorem. This does not prove hardness of unbudgeted unconstrained subfamily existence, much less of finding any second Hamilton cycle as in Sheehan's conjecture.

## Reduction from 3-dimensional matching

Take [perfect 3-dimensional matching](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf) on disjoint sets X,Y,Z of size r≥1, with a list of triples T⊆X×Y×Z. Elements are called resources. Build a red Hamilton rim with marked cut positions in this circular order:
```
all triple reference positions (one per triple);
for each resource u: left delimiter, all its triple-incidence positions, right delimiter.
```
Distinct positions are disjoint red edges a_i b_i, with four rim vertices a_i,b_i,z_i,w_i per position in cyclic order. A switch on cuts i_1,…,i_k removes a_{i_j}b_{i_j} and adds b_{i_j}a_{i_{j+1}}, closing the indexing cyclically. This is one simple alternating 2k-cycle and has no reversed cut orientations. Each position belongs to exactly one switch.

For each u, require the two-cut square on its left and right delimiters. For each triple t=(x,y,z), give an optional four-cut switch (length eight) on its reference and its three incidence positions, in that order. Put a unit cost on every optional switch and a budget of r.

Applying all mandatory squares splits H into a main cycle with every triple reference, and exactly one resource cycle for each u containing its incidence positions. These cycles are disjoint: the delimiter intervals are disjoint blocks of the red rim. A resource cycle whose label is not covered by any chosen triple cannot be touched by an optional switch at all. If the resulting factor is Hamiltonian, all 3r labels must therefore be covered. At most r triples cover all 3r labels only if there are r pairwise disjoint triples, i.e. a perfect 3-dimensional matching.

Conversely take a perfect matching. Apply its optional switches in any order. At each step the three resource cycles for that triple are distinct and have not been touched. Its reference lies on the current main cycle, which remains intact as one cycle between steps. Deleting one cut from each of four cycles leaves four paths, and the cyclic blue matching joins those four paths into one cycle. Thus each step merges its three new resource cycles with the main one; after r steps the factor is Hamiltonian. The proof is literal connectivity, independent of any determinant or orientability convention.

This gives a solution bijection at the budget: feasible subfamilies correspond exactly to perfect 3-dimensional matchings. Checking a specified switched factor is polynomial, so the budgeted decision problem is NP-complete. In particular, a bounded-cost version of the all-or-nothing determinant algorithm cannot extend to all triple-coordinate blocks without giving a randomized solution to an NP-complete problem.

## Completing the host to a simple bipartite quartic

There are q=4|T|+6r cut positions, q≥6. Color a_i,z_i on one side and b_i,w_i on the other. The rim respects this bipartition. Every active a_i,b_i already has one blue edge from its prescribed switch; together these edges are a perfect matching on the active vertices. Complete that blue factor by a second perfect matching on a_i,b_i avoiding both this matching and the red cut edges a_i b_i. The allowed bipartite graph is (q−2)-regular (the two forbidden matchings are disjoint), so Hall's theorem gives a perfect matching computable in polynomial time. Finally on the spacer vertices add z_i w_{i+1} and z_i w_{i+2}, indices modulo q. These are disjoint perfect matchings and neither uses the red spacer edge z_i w_i. No extra edge is part of a prescribed switch. All vertices now have degree four; the rim is still Hamiltonian and the graph simple. The budgeted choice is unchanged by completing the host.

## Exact replay and scope

`node replay-eight-switch-budget.cjs` creates 480 literal simple bipartite quartics from 3-dimensional matching instances with both yes and no cases. It checks all 41,114 within-budget subsets, a base cycle-count check for each instance, and 88 instances having multiple witnesses. Connectivity tests are independent of the determinant identity. Abstract grouped-by-three linear delta-matroid hardness is already discussed in [Koana and Wahlström's FPT work](https://arxiv.org/abs/2502.13654); the reduction here realizes the obstruction with actual planted-rim switches in simple bipartite quartic hosts. No literature priority claim or Lean formalization. Sheehan's conjecture remains open.
