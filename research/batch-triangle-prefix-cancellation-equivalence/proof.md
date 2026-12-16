# Signed chronological triangle counts under uniform numerical cancellation

In the exact rational arithmetic model, let WantedProduct ask for the entries (XY)[u,v] in any prescribed set Q, from sparse factors X: U×K, Y: K×V. Let M=nnz(X)+nnz(Y) and q=|Q|. An offline chronological triangle problem gives initial adjacency A and an entire sequence of scalar weight changes at distinct unordered pairs, and asks for every exact chronological triangle count (or every change of count). Edges of weight zero may be absent. Vertices touched by neither representation are not enumerated. The result below is a parameter-preserving reduction, not a lower bound for either problem.

**Theorem.** WantedProduct reduces with O(M+q) bookkeeping and sparse representation to chronological triangle counting on 2M initial weighted edges and exactly 4q distinct changed pairs. The old count is known zero. For every prefix j, its net perturbation D_j satisfies rank_Q(A D_j)≤2, nnz(A D_j)≤2M, and A D_final=0. At the end of each four-edit group the chronological triangle count is zero. Initial and perturbation graphs have no triangles separately (for any prefix). Both routines work over exact signed Q.

## Construction and rank proof

Replace each u∈U and v∈V by two twins u0,u1 and v0,v1 with identical old incidence weights. The three shores U', K, V' are disjoint. X' duplicates the rows of X and Y' duplicates the columns of Y. In this order the symmetric matrices are
    A = [ 0    X'    0  ;  X'^T   0   Y'  ;  0   Y'^T    0 ],
    D = [ 0     0    E  ;    0     0    0  ; E^T    0     0 ],
    AD = [ 0    0    0  ;  Y'E^T   0   X'^T E  ;  0  0  0 ].
The nonzero weighted edges in A connect K to the outer shores, so A is bipartite, and those in D connect U' to V', so every D_j is bipartite. The old count is zero.

For each wanted (u,v), in a consecutive group, make the following four changes to its 2×2 twin block of E:
    (u0,v0): +1 ; (u0,v1): −1 ; (u1,v0): −1 ; (u1,v1): +1.
Each physical unordered pair occurs only once because Q is a set. Write c(E) for two column sums and r(E) for two row sums of this block. The five successive states are
    E         r(E)    c(E)
    [0,0;0,0] (0,0)   (0,0)
    [1,0;0,0] (1,0)   (1,0)
    [1,-1;0,0](0,0)   (1,-1)
    [1,-1;-1,0](0,-1) (0,-1)
    [1,-1;-1,1](0,0)  (0,0).
For this block, the K×U' output of Y'E^T consists of the original Y column v multiplied by the row sums, and the K×V' output of X'^T E consists of the original X row u (transposed) multiplied by the column sums. Every completed block therefore contributes zero to AD, regardless of how it overlaps other blocks at a twin vertex. At any prefix only its current block can contribute. Its column space lies in the span of those two original input vectors, proving the rank bound. The at most two columns on each shore have supports bounded by the corresponding factor incidence list, so nnz(AD_j)≤2(nnz(X[u,:])+nnz(Y[:,v]))≤2M.

Every triangle in the current whole graph A+D contains a single U'–V' edge and one K vertex. The coefficient on any one of the four updated edges for (u,v) is exactly sum_k X[u,k] Y[k,v]. There are no triangles with two updated edges because edges within U' and within V' are absent. Thus the four chronological differences are +p, −p, −p, +p for p=(XY)[u,v], and the preceding group's total is zero. In particular if the oracle outputs absolute counts the first count of a group already gives p. Neither D_j³ nor the quadratic mixed term contributes to a triangle at any step. There is no numerical detection, randomized isolation, or promise about input values.

## Parameter-preserving converse and the literature

For the general signed chronological problem (not even requiring distinct changed pairs), each update to {u,v} changes the triangle count by its increment times the dot product of the two incident weight vectors just before that update. Give each vertex one row for its old adjacency and one row per aligned dyadic interval of prior changes, coalescing each row by opposite endpoint. The interval-prefix decomposition uses O(log(t+2)) rows per vertex and per update. All such rows have O(m+t log(t+2)) total stored incidence contributions: each edit contributes to one interval per scale and two orientations. Thus one sparse product of the row table and its transpose, with O(t log²(t+2)) wanted row pairs, returns every pre-edit dot by summing its appropriate row pairs, then returns all chronological outputs after multiplying by increments and taking prefix sums. This reduction takes input/output-linear work up to logarithms, with sparse labels and no scan over isolated vertices. Repeated edits are additive events; the zero self-diagonals exclude any reuse of the changed pair in the two remaining triangle factors.

This is the standard dyadic pair-equality factorization pattern of [Duraj, Kleiner, Polak, Vassilevska Williams, SODA 2020](https://people.csail.mit.edu/virgi/RangeQueriesAndTriangles.pdf), §3 Lemma 1.1; it is not a claim that the interval trick is new. Their §5 rectangular comparison already gives the same unrestricted exponent after substitution of the modern rectangular backend. The new reduction here is in the opposite direction, showing that the extremely strong signed numerical-cancellation promise above does not restrict the offline chronological task below general wanted multiplication, up to these polylogarithmic transformations. For 0<theta<1 fixed, q=M^theta maps to 4q edits over O(M) initial edges, while the converse preserves theta with polylog slack. In particular, an m^(1.3+eps) chronological algorithm relying only on final AD=0, or on the two stated numerical rank/support bounds at every prefix, would give m^(1.3+eps) for arbitrary q=m^.9 wanted products. This is **not** an impossibility statement or proof of a lower bound near 1.3; a stronger wanted-product algorithm would be a way around the obstruction. A structural sparsity promise, not the numerical rank alone, is used in the earlier conditional prefix speedup.

## Nonnegative weights variant and unweighted limitation

For a nonnegative-weight increment-output version, add baseline weight 1 to all four twin edges for every wanted pair, then apply the same signed additive changes. These four weights are always between 0 and 2. If X,Y are binary, the whole graph's weights stay in {0,1,2}; signed rational X,Y can be split into four pairs of nonnegative factors and answers recombined by signs. All old adjacency twin columns still agree because baseline blocks have four equal entries. Thus the same column-space proof (using the now enlarged full old twin columns) gives rank≤2, at most O(M+q) nonzeros in the mixed output at every prefix, and final zero. The four weight differences still reveal p since each triangle uses only one U'–V' edge. Old triangle count need not be known in this variant: it is for relative increments, not a reduction requiring the absolute initial count as an extra input.

True unweighted toggles have an extra obstacle. With distinct effective toggles, trace(AD_final)=−2 times the number of deletions, since old weight is 1 precisely on removed edges and zero on inserted edges. So AD_final=0 rules out deletions in that model; then D_final is nonnegative. We do not claim the tight signed numerical-cancellation reduction for that unweighted case.

## Replay

Run python3 replay.py. It independently computes exact rational matrix products and matrix ranks, checks every prefix and every triangle total against literal triple enumeration, and checks the no-old-count nonnegative variant through increments. It also verifies a chosen rank-two witness; zero and repeated wanted-list entries are normalized by output masks. No Lean or fast matrix implementation is claimed.
