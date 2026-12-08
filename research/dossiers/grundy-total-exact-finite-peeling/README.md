# Exact finite order bound for Grundy total domination

December 8, 2026. Let G be a nonempty finite simple C₄-free bipartite graph of minimum degree at least two. Write N=|V(G)| and r=γ_gr^t(G)/2, where γ_gr^t is the Grundy **total** domination number. Then

    N ≤ (r+1)(r+2)/2.

Equality holds exactly when G is the graph obtained by subdividing every edge of K_(r+1) once. Thus for every N≥8 the exact minimum in the class of [Brešar–Henning–Rall Question 1](https://arxiv.org/pdf/1601.07525) is the smallest even integer 2r satisfying (r+1)(r+2)/2≥N. The order-six minimum is 4. This is a written finite strengthening, not a Lean proof or established priority. The original one-side decomposition is Proposition 8.3 / Theorem 8.4 of the cited paper; use [draft #376](https://github.com/derekblair/math-proofs/pull/376) for the one-side equality criterion and [draft #375](https://github.com/derekblair/math-proofs/pull/375) for the exact-order subdivision construction. The new step is a degree-two peeling bound.

## Preliminaries

A legal one-side sequence uses fresh opposite-side witnesses. Reversing the witness pairs shows that the maximum lengths on the two sides are equal; concatenating maximum side sequences shows that their common length is r. A legal prefix on a side can be continued by any legal sequence in the residual incidence graph, provided discarded selectable vertices cannot see surviving witnesses. In a C₄-free graph with witness-side degree at least two, the degree of any selectable vertex is at most the side maximum: for each of its neighbors pick a second neighbor, which is distinct and sees no other witness in that chosen neighborhood. In particular Δ(G)≤r for the admissible graphs here.

## Degree-two peeling

Prove the bound by induction on r. Suppose first that G contains a degree-two vertex a, and name its own side A. Select a and delete a and its two neighbors in B. Every other selectable vertex loses at most one neighbor, so no selectable isolates are created. A surviving witness in B retains its full original neighborhood.

While a selectable leaf exists, select one such leaf with sole neighbor b. Delete b and all selectable leaves at b, including the one selected. The other leaves in the group are discarded because they would now be isolated, not counted as selections. This creates no other selectable isolates. No surviving B vertex loses any neighbor, because all discarded selectable vertices had no neighbors outside the already covered B vertices and b. Thus the actual selections form a legal prefix and all surviving witnesses keep degree at least two throughout.

After i leaf steps, precisely i+2 witness vertices have been deleted. Every current selectable leaf at a particular surviving b had some other original neighbor among those deleted witness vertices, by the original minimum degree. These other neighbors must be distinct for leaves at the same b, since sharing one as well as b would form a four-cycle. Therefore the next leaf step deletes at most i+2 selectable vertices and one witness. If the procedure takes k leaf steps, the total number removed is at most

    3 + sum_{i=0}^{k−1} (i+3) = (k+2)(k+3)/2.

There are k+1 actual selections. At termination the residual graph is either empty or again admissible. If empty, k+1≤r gives the result directly. If nonempty, its common side rank ρ is at least two and ρ+k+1≤r, since a residual sequence can follow the prefix. Let F(x)=(x+1)(x+2)/2. Induction and the deletion bound give N≤F(k+1)+F(ρ), while

    F(k+1+ρ) − F(k+1) − F(ρ) = (k+1)ρ−1 > 0.

Hence in this case the bound is strict. Equality in the degree-two case thus requires an empty residual and k+1=r. Exactly k+2=r+1 vertices of B were deleted, so A has size F(r)−(r+1)=r(r+1)/2. The sharp per-shore equality criterion of #376 (applied with A the witness side) now identifies G as the complete-graph subdivision.

## Graphs of minimum degree at least three

Choose any first selectable vertex a. Delete a and N(a), which removes at most r+1 vertices. Other selectable vertices lose at most one neighbor and retain degree at least two; surviving witnesses retain full degree. The residual is nonempty because each shore initially has at least three vertices, and no remaining selectable vertex becomes isolated. Its rank is at most r−1, so induction gives N≤r+1+F(r−1)=F(r).

If equality held, every first choice on either side would have to delete r+1 vertices, so G would be r-regular, with r≥3. Each shore would have at least 1+r(r−1) vertices: the r neighbors of a given vertex have disjoint sets of other neighbors by C₄-freeness. Therefore N≥2[1+r(r−1)]>F(r) for r≥3, a contradiction.

Complete-graph subdivisions have the claimed rank and attain F(r). For exact N≥8 use a cycle plus extra edges on the least t with binom(t+1,2)≥N and then subdivide, as in #375. No admissible graph exists below six vertices (minimum degree two forces a cycle, which must have length at least six). At N=7 the only possible bipartition sizes are three and four; the four vertices would require four distinct pairs among three opposite vertices, impossible.

## Author exact replay

Run `node research/dossiers/grundy-total-exact-finite-peeling/check.cjs`. Literal linear-incidence enumeration on up to six labeled vertices in a designated shore gives 85,212 admissible matrices and 8,775,719 covered-set states. It checks both side maxima, the order bound and equality, plus 746,452 degree-two starts and leaf-group trails, including 147,267 nonempty residuals. This is a diagnostic, not the proof of the unbounded theorem. No Lean, priority, or merge claim.
