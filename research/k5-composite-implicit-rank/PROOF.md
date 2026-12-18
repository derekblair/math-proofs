# Sparse exact K5 under composite implicit rank on two edge roles

Given a tagged five-role signed weighted K5 sum, let m count input structural edge entries and n count labels. On any choice of disjoint tagged edge roles AB and CD, use the nonzero AB edges as rows and the nonzero CD edges as columns. Define the implicit composite matrix H by
[
H_{(a,b),(c,d)}=w_{AC}(a,c)w_{BC}(b,c)w_{AD}(a,d)w_{BD}(b,d).
]
If some choice gives polylogarithmic rank, the exact sum can be found and the promise checked without listing H or receiving its factors. The bound below is O(n+m^(13/8+ε)) arithmetic work using a square exponent 9/4, or O(n+m^(45/28+ε)) with the pinned O(n^(25/8+ε)) rectangular dense backend. The same bit exponents apply over Q with integer polylog-bit weights or one supplied polylog-bit common denominator per original factor, and rational bilinear backends. This is an additional structured class, not an unrestricted K5 speedup, production benchmark or a Lean proof.

## Exact signed K4 oracle

Delete vertices of current degree at most Δ one by one using the structural graph and assign each K4 to its first deleted vertex. For such a vertex, collect its neighbors in the other three roles. The remaining contribution containing it is a signed triangle sum on those neighbors, with incident edge weights absorbed as unary weights and the removed vertex weight multiplied once. Using the dense square algorithm and deterministic adjacency dictionary lookups, this costs O(d^(ω+ε)) for degree d, including preparation of the three dense factor tables. Summing over removals gives Õ(m Δ^(ω−1+ε)) since each edge is charged only at removal of its first endpoint. Isolated vertices take only the input setup cost.

On the surviving O(m/Δ) labels, there is a dense fallback O(N^(ω+1+ε)) by fixing one role vertex and counting its remaining signed triangles. Alternatively form the N²×N matrix of AC-BC wedge weights and multiply it by the N×N weighted CD matrix; take the entrywise inner product with the N²×N AD-BD wedge matrix and apply row weights from AB. Place unaries in the appropriate factor or row once. Explicit preparation and inner product cost O(N³), so the pinned rectangular O(N^(25/8+ε)) bound applies. Both routines give signed exact K4 counts, not a detection heuristic. Balance Δ≈m^1/2 for ω=9/4 with the square fallback, or Δ≈m^(17/35) with the 25/8 dense backend. The respective exponents are 13/8 and 45/28. The backend assumption and rectangular reference are as in the sibling [active-edge quotient packet](../k5-active-edge-signature-quotient/proof.md). The simple square fallback uses no rectangular assumption.

## Recognizing and factoring H without building it

For a selected row set S and column set T, the sum of H² over S×T is a signed weighted K4 oracle call with AB and CD indicator masks and each of AC, BC, AD, BD squared. More generally the weighted sum of H over such a rectangle is the same K4 call with arbitrary weights on supported AB and CD. On an invertible pivot minor P=H[I,J], store
[
U=H[:,J]P^{-1},qquad V=H[I,:],qquad R=H-UV.
]
The squared residual over S×T is exactly the H² term minus twice the sum of r weighted K4 terms using AB weights U[:,i] and CD weights V[i,:], plus the ordinary product of restricted Gram matrices. The latter costs O(r²m). In an ordered field the result vanishes exactly when the residual on the rectangle is zero. Bisection on S and then T therefore finds a new residual pivot using O(log m) norm queries, and the Schur complement decreases residual rank by one. Recompute the required row and column factors from individual sparse entry lookups and an invertible O(r)-square pivot minor. Stop at zero residual or reject beyond the promised cap. There are at most 15 disjoint edge-role pairings. Failed capped probes can precede an unrestricted fallback without changing that routine's larger exponent.

For bits, clear input denominators per original factor, then use integer products and skeleton determinants. For each pivot the only denominator in U is the common determinant of P, whose numerator/denominator and cofactors have polylogarithmic bits for polylogarithmic rank. Exact norm and final contraction clearing preserve one common denominator as needed. Recursing a fixed rational bilinear backend gives only polylogarithmic intermediate bit lengths; unrestricted unrelated per-entry rational denominators are not covered by this bit bound.

## Contracting without nonseparable column factors

The use of raw pivot rows for V is essential. On an actual CD column (c,d), each row of V is the product of the original two unaries F_C((a_i,b_i),c) and F_D((a_i,b_i),d), with (a_i,b_i) the corresponding pivot row. For each rank index, first obtain an E-indexed weighted ABE triangle count, with AB edge weight multiplied by the corresponding U column and original A/B/AB weights. Next count a weighted CDE triangle using the two raw-row unary factors and the resulting E unary. Use the original CD, CE and DE weights, and place original C/D/E unaries once. The sum over the rank indices expands to the original K5 sum. Both steps use the tagged signed triangle algorithm in the [two-wedge packet](../k5-implicit-wedge-rank/PROOF.md), already below either K4 exponent.

## Strictly larger recognizable class

Two low-ranked wedges on an AB role imply low composite rank by taking pairwise products of their row features and retaining actual CD columns. Conversely, for n0 vertices per role, use AB and CD perfect matchings of weight 1, and let S=J+I (entries 1 off diagonal, 2 on it). Use dense AC, BC, AD and all four E-incident relations S, and dense BD with entries the inverse cube of corresponding entries of S. The composite matrix on matching AB and CD is all ones. Yet every individual wedge matrix for every row-edge role and every third role has full column rank n0:

* For row roles AB and CD themselves, match indices. The third-role matrix has diagonal/off-diagonal profile given by S² or S^(-2) entrywise, which is full rank. This covers the E-mode as well.
* For any other (dense) row role, at most one link to the third role is a matching. If there is one, fix the other endpoint and vary the matching endpoint, giving a nonzero diagonal matrix after ordering. If both links are dense, fix one endpoint; the remaining rows are a full-rank dense factor (S or entrywise S^(-3)) times an invertible diagonal. These constant off-diagonal matrices have nonzero scalar eigenvalue off the all-ones direction and positive row sums.

Thus the new recognition can apply even when no row role has any low individual wedge rank. The earlier triangle-exponent method remains preferable when its stronger promise is met. This construction concerns a rank promise and not a lower bound on algorithms for any of these inputs.

Run `python3 control.py` for exact signed Fraction oracle checks and strict rank separation on small instances. Those use literal triangles and K4 counts rather than fast multiplication; they are correctness controls, not benchmarks.
