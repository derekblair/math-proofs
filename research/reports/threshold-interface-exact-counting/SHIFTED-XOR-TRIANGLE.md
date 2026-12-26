# Exact shifted XOR counting via weighted triangles

Let N=2^m and f,g,h be dense tables on F₂^m. Count ordered pairs (x,y) satisfying f(x)+g(y)<h(x⊕y), with equality excluded. This is a scalar count with an arbitrary signature-dependent threshold, not ordinary Walsh convolution.

## Negative triangles to one count

Pad the three parts to size s, a power of two, using a positive edge penalty P>2 times every original magnitude for missing edges and dummy vertices. Write U(i,k)+V(k,j)−W(i,j) for a triangle's weight. Penalty on an edge of the third type uses W=−P. Set N=s² and M>max|U|+max|V|+max|W|. Define x=(i⊕k,k), y=(ℓ,j⊕ℓ), f(x)=U(i,k)−Mk, g(y)=V(ℓ,j)+Mℓ, and h=W. Both maps are bijections of the dense tables. At k=ℓ, x⊕y=(i,j). Every k>ℓ pair passes and every k<ℓ pair fails, independently of the XOR. Thus the negative triangle count is the XOR count minus s²·binom(s,2), with O(s²) setup. Shifts Mk can be generated using repeated addition over the real RAM.

The predicate compiles to O(N) ordinary threshold gates at depth two, with 2m input bits. The x and y table lookups use threshold minterms. For each target XOR word z, use signed radix-2 sum L_z with i-th term 2^i(x_i−y_i) for z_i=0 or 2^i(x_i+y_i−1) for z_i=1. Digits are −1,0,1, so the highest nonzero digit cannot be canceled. The selector is [L_z≥0]−[L_z≥1], a difference of two ordinary bottom threshold gates. The top weighted threshold implements the comparison. Polynomial-range integer inputs yield logarithmic-bit gate weights. For a parsimonious reduction to general depth-two threshold counting or decision, replace the signed shift by a deterrent on k≠ℓ, implemented by two additional bottom comparison gates (k>ℓ and ℓ>k); the known baseline is only needed in the three-table XOR interface. The reduction uses exponentially many gates in the Boolean input width, so it says nothing directly about polynomial-size threshold circuits or P versus NP.

## Reverse reduction and truly subquadratic upper bound

Pad the XOR width m to even if necessary with a high bit that is zero for original indices. Give the new f and g positions large positive weights and new h positions large negative weights to reject dummy pairs. Write N=s² after padding. Partition all pairs by d=k⊕ℓ, with x,y in the same coordinates as above. For each d use the triangle edge arrays
- U_d(i,k)=f(i⊕k,k);
- V_d(k,j)=g(k⊕d,j⊕k⊕d);
- W_d(i,j)=h(i⊕d,j⊕d).
Their negative triangle counts sum to the desired count. This costs O(s³+s T(s)) with a triangle count routine of time T(s).

For real weights, Alman–Vassilevska Williams (2026), Lemma 36(a) and the proof of Theorem 35, find the predecessor p, the largest available A[i,k]+B[k,j] ≤ W(i,j), for each (i,j) in each middle-vertex block. Once that predecessor is found, count sums <p where p=W(i,j), or sums ≤p where p<W(i,j); if there is no predecessor, return zero. These are two extra calls per block of the exact pivot comparison-count type the proof already uses (ignore irrelevant positions). The call count, number of positions and list sizes retain the same bounds. Thus their argument gives the same Las Vegas O(s^2.998) expected time for negative triangle counts with real comparisons, additions and subtractions plus integer bookkeeping. The reverse reduction gives **Las Vegas O(N^1.999) expected time** for the dense shifted XOR count. This is a reduction using the new algorithms, not a new thin matrix product theorem or an independent verification of that preprint. Its Theorem 2 already gives truly subcubic APSP and zero triangle; the old APSP hypothesis cannot be used as conditional hardness.

For integers there is also an elementary O(B)-call reduction from negative to zero triangle counts on B-bit weights. For a triangle, S_j is the sum of its three weights rounded down after division by 2^j. Then S_{j−1}=2S_j+R_j, with R_j the sum of the three exposed bits. Initially each floor is −1 or 0. Negativity can disappear only once, at S_j=−1 and R_j∈{2,3}; nonnegativity persists. Count starting negatives (three target sums) and subtract each crossing count (two targets per digit). Encode each crossing using edge label 4 floor(w/2^j)+bit and target −4+R_j; the residue distinguishes the floor sum. Conversely, subtract counts at strict thresholds 1 and 0 for the number of zero triangles. With sum W of the f,g integer grade spans, integer-polynomial Walsh transform, ordinary polynomial products, inverse Walsh and coefficient prefix sums alternatively use Õ(N(W+1)) word operations with exact modular arithmetic. With K distinct values in one of the three signed tables, choose that table as the target by symmetry of x⊕y⊕z=0. Per value, sort source grades, group rows into B-sized blocks, count each block's common accepted y-prefix by one Walsh convolution and enumerate the fringes. The monotone prefix lengths bound the fringes by BN per value; B≈√N gives Õ(K N^1.5), independent of coefficient size.

## Checks and sources

Run `node shifted-xor-triangle-replay.js`: 242 cases, 12,129,722 exact pair classifications, 518,634 matched XORs, and 978,687 reverse-fiber and digit checks. Independent review: 100 shifted triangle cases, 109,225 exact XOR selectors plus off-target checks, and 100 bounded-span Walsh cases. `ShiftedXorTriangle.lean` checks local grading, XOR cancellation, signed gate selection, integer crossing and pivot logic with Lean 4.34.1, standard axioms only. Global counting and runtime proofs are prose.

- Alman and Vassilevska Williams, [Truly Subquadratic 3SUM and Truly Subcubic APSP](https://arxiv.org/html/2610.06783v1), §1.2, Lemma 36(a), Corollary 38 and Theorem 35.
- Vassilevska Williams and Williams, [Subcubic Equivalences Between Path, Matrix, and Triangle Problems](https://people.csail.mit.edu/virgi/tria-mmult-jv.pdf).
- Alman and Li, [Kronecker Powers, Orthogonal Vectors, and the Asymptotic Spectrum](https://arxiv.org/html/2509.14489v1), for ungraded sparse matrix-vector interfaces.
- Williams, [New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates](https://theoryofcomputing.org/articles/v014a017/), for exact SAT versus full evaluation.

Primary sources checked 2026-12-01. Live Google priority review is incomplete; no first-discovery or best-known assertion. This covers the dense shifted XOR table model, not unrestricted exact threshold counting.
