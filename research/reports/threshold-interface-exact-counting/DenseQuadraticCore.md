# Deterministic exact counting at positive density for Boolean quadratic systems

December 7, 2026. Abstract computational complexity result; no security or deployment application. Not an unrestricted SAT algorithm or a resolution of P vs NP.

## Result
Let Q be an arbitrary finite system of degree-at-most-two multilinear polynomials on the Boolean cube F_2^n. Let N be the input size, and fix a nonnegative integer t. There is a deterministic algorithm that either returns the exact number of common zeros, or correctly certifies that their fraction is strictly less than 2^{-t}, in time

    N^{O((t+1) 6^t)} · 2^{O((t+1)^2 9^t)}.

In particular, under the promise of any fixed positive solution density, exact counting is polynomial-time, even with an unbounded number of equations and arbitrary interaction graph. For densities at least an inverse power of log N, the bound is quasipolynomial. The counting algorithm does not rely on random sampling or approximation.

There is a sharp degree distinction: the corresponding exact-count promise for general degree-three systems with density at least 1/2 is already #P-hard. This follows by the elementary selector argument at the end, not from an unrestricted quadratic solver.

## 1. Polar rank and a density obstruction

For q of degree at most two, let A_q denote the alternating polar form

    B_q(x,y)=q(x+y)+q(x)+q(y)+q(0).

Its matrix over F_2 has off-diagonal entries equal to the squarefree quadratic coefficients and zero diagonal. The map q -> A_q is linear. If its rank is r, the normalized quadratic character sum has absolute value either zero or 2^{-r/2}. Indeed square the signed sum and replace the second input by x+h. The inner character over x cancels except for h in the radical of A_q. The remaining character on that radical is linear up to the constant and is either zero or its full size. Hence the square, if nonzero, is 2^{2n-r}.

Let M be the vector space spanned by the polar matrices of the given equations. For a subspace H <= M of dimension h with every nonzero matrix having rank at least R, choose independent polynomial lifts q_1,...,q_h in the original equation span. The common zero set of the original system is contained in that of the lifted equations. By Fourier indicator expansion its density delta satisfies

    delta <= 2^{-h} + 2^{-R/2}.

Set R0=2(t+2). If h>=t+1 and R>=R0, the right side is at most 2^{-(t+1)}+2^{-(t+2)}<2^{-t}. Thus a high-minimum-rank subspace of dimension t+1 is an explicit certificate of density below the threshold.

## 2. Rank-gap splitting without a maximum-subspace oracle

Use rank thresholds R_i=3^i R0 for i=0,...,t+1, in descending order. Maintain H, initially zero, and greedily extend it at each threshold while some A in M has

    rank(A+B) >= R_i for every B in H.

Such an extension preserves the minimum nonzero rank and increases dimension by one. Stop and certify low density if dimension exceeds t. Otherwise the nested maximal-by-inclusion subspaces have nondecreasing dimension as thresholds decrease. Among t+1 adjacent transitions there must be one no-growth transition. At that transition let R be the lower threshold, so H has minimum rank at least 3R and is maximal by inclusion at R.

Every A in M now has a low-rank representative in its coset A+H of rank <R: otherwise A would extend H. This representative is unique, since two differ by an element of H with rank <2R. Let L be the set of all rank-<R elements of M. If A,B in L, represent their sum by C in L modulo H. Rank subadditivity gives rank(A+B+C)<3R, so that element of H is zero. Thus L is a linear space, and M=H direct-sum L. All nonzero H elements rank at least 3R, all L elements rank <R, dim H<=t, and R<=3^t R0.

### Deterministic extension search
Let A_1,...,A_m be a basis for M. If any combination A(x) is a valid extension at threshold R_i, for each B in H choose one R_i-square minor of A(x)+B nonzero at that witness. The product of these determinant polynomials has degree at most D=R_i |H| and is nonzero at the witness. Reduce each coefficient variable modulo x_j^2=x_j. The resulting multilinear polynomial is still nonzero. Choose an inclusion-minimal support S with a nonzero coefficient; evaluating at the Boolean indicator of S gives a nonzero value, because no proper subset of S has a nonzero coefficient. Hence some valid extension is a sum of at most D basis elements. Enumerate these subsets and check the ranks against every B in H; this either finds an extension or certifies none exists. If R_i>n there is no extension trivially.

As long as h<=t, D<=R0*3^{t+1}*2^t=O((t+1)6^t). The greedy search uses N^{O((t+1)6^t)} operations. Once a gap is found, computing the representatives of the original basis by listing H's at most 2^t elements yields a basis of L and polynomial lifts for both summands. Include the kernel of the polar map (affine linear polynomials); these lifts and the kernel span all original equations.

## 3. Bounded-rank alternating spaces have a small common linearization core

For a linear alternating-form space L in which each matrix has rank <R, construct a subspace K on which every form vanishes pairwise. Start with K=F_2^n. If some A_i in L has nonzero restriction to K×K, choose u_i,v_i in K with A_i(u_i,v_i)=1, then replace K by K intersect rad(A_i). Test basis forms only. The selected pair vectors are linearly independent: pair a purported dependence with the two vectors of the earliest nonzero pair block using its A_i, since all later pairs lie in that form's radical.

After s steps, one can construct a combination of A_1,...,A_s having rank at least 2s. Work backwards through the selected pair blocks. Suppose a chosen combination of later forms is nondegenerate on the span W of the later blocks. Orthogonally project the next pair u_i,v_i to the orthogonal complement of W with respect to that combination (the corrections exist uniquely since the restriction on W is nondegenerate). Adding A_i leaves both the later block and its cross couplings unchanged because W lies in rad(A_i); it toggles the pairing of the projected current pair by 1. Choose whether to add A_i so the pairing is 1. The enlarged restriction is then nondegenerate of dimension two more. Inducting backwards through all blocks proves rank at least 2s. Equivalently the alternating Pfaffian on the selected 2s vectors has coefficient 1 at the multilinear product of the s combination coefficients.

Since that combination remains in L, 2s<R. Each radical intersection loses fewer than R dimensions, so after at most floor((R-1)/2) steps the process terminates with

    codim K <= (R-1) floor((R-1)/2) = O(R^2),

and all polar forms from L vanish on K×K. Gaussian elimination computes the intersections and offending pair vectors deterministically.

## 4. Count exactly on each affine branch

Choose any complement W of K. Enumerate all 2^{codim K} cosets y+K. For each coset fix y and substitute x=y+z, z in K. Each polynomial lift of L becomes affine linear in z because the restriction of its polar form to K×K vanishes. The same is true for the polar-kernel equations. Solve the resulting affine linear equations by Gaussian elimination; no solution contributes zero. Otherwise parameterize their affine solution space by d free Boolean coordinates.

On that affine space the h<=t lifted H equations are arbitrary quadratics. Count common zeros by the exact Fourier sum over their 2^h linear combinations. Each signed quadratic sum is polynomial-time: choose a nonzero cross term x_i x_j and write the polynomial as

    x_i x_j + x_i a(z) + x_j b(z) + c(z),

where a,b are affine linear and c is quadratic. Summing over x_i,x_j gives 2(-1)^{c(z)+a(z)b(z)}. The remaining polynomial is still quadratic, so recurse; a purely affine linear signed sum is zero unless its linear part vanishes, in which case its magnitude is the full cube size. This computes signs and magnitudes exactly.

The cosets partition the cube, so add their counts. There is no double counting. Combining the rank search, O(R^2) core enumeration, 2^h exact character sums and polynomial-time elimination yields the stated bound. If the algorithm reports density below 2^{-t}, its high-rank subspace certificate proves that statement; otherwise the returned integer is exact even on inputs outside the promise where the splitting procedure succeeds.

## 5. Degree-three boundary

Given any quadratic system Q(x)=0 in n Boolean variables, introduce one selector bit z and replace each equation by z q_i(x)=0. These have degree at most three. Every assignment with z=0 satisfies them; assignments with z=1 satisfy exactly the original system. The density is at least 1/2 and the exact count is 2^n plus the original count.

Exact counting for unrestricted quadratic Boolean systems is #P-hard (a Boolean circuit can be represented with its uniquely determined gate-value variables using quadratic equations for AND and affine equations for XOR/NOT). Thus the promised exact-count result cannot extend to arbitrary cubic systems unless #P collapses to FP. This is an abstract counting reduction.

## Verification

- DenseQuadraticCore.lean (Lean 4.34.1 with matching Mathlib) checks the general rank-gap representative uniqueness and additive closure using only subadditivity; the minimum-support multilinear witness; the strict dyadic inequality; the affine-slice polar identity; the signed two-variable Gaussian-sum identity; and exact selector-gated cardinality. It prints only standard Mathlib axioms, no sorry/native_decide. The full algorithm and alternating-form compression proof are written, not end-to-end Lean.
- dense-quadratic-replay.cjs uses synthetic abstract Boolean polynomials only. Exact literal counting on 285 nonempty fixtures (76,184 total input assignments over the 300 fixture generation; 285 independent signed-sum checks), 310 reverse rank-witness checks, and a sparse-extension fixture requiring four low-rank basis terms. A 28-variable fixture with one high-rank form and a two-coordinate linearization core gives precisely 69,215,232 solutions, matching independent product computation. A 64-variable fixture with two high-rank forms and a two-coordinate core gives exactly 2,594,231,717,455,724,544 solutions, again matching an independent product formula. No real-world target or security material is used. The checker additionally enumerates the small low-rank span as a test assertion; this exponential assertion is not part of the proposed asymptotic algorithm.
- Prior work directly relevant to context: [Counting Solutions to Polynomial Systems via Reductions, SOSA 2018](https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.SOSA.2018.6) gives deterministic additive approximation, not the exact positive-density result as stated here. [Deterministic NC Quadratic Root Counting in Characteristic Two, arXiv:2609.12669](https://arxiv.org/abs/2609.12669) addresses one quadratic. [Affine spaces of symmetric or alternating matrices with bounded rank, arXiv:1507.06213](https://arxiv.org/abs/1507.06213) studies bounded-rank affine spaces. [A Weak Regularity Lemma for Polynomials, CCC 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.14/LIPIcs.CCC.2026.14.html) concerns rank-regular decomposition. Targeted literature searches are preliminary; no novelty or priority claim. No unrestricted complexity result.
