# Exact C4 counts from low finite-field adjacency rank, with no supplied factors

Let p be a fixed prime. Let A be the binary incidence matrix of an ordinary bipartite adjacency-list input with n total vertices and m edges, and d=rank_Fp(A). Exact integer counting of unoriented four-cycles, and an actual witness when the count is positive, take deterministic bit time

    Õ(n+m+p^d).

No basis, rank bound, partition beyond the bipartition, or compressed representation is supplied. For arbitrary undirected simple graphs the same theorem holds with d the rank of their ordinary adjacency matrix: take the bipartite double cover on the two copies of the vertices. Each original C4 has exactly two bipartite lifts (one per alternating side assignment), and a bipartite C4 always projects to four distinct original vertices, since any repeated across-shore index would require a loop. Divide its count by two and project a witness.

This is independent of Hamming covers. At p=2 the full parity-dot matrices A_(u,v)=u·v with labels u,v∈F2^d have N=2^d vertices per shore and Θ(N²) edges. Any two rows (or columns) differ on N/2 coordinates, so no Hamming ball of radius <N/4 can contain two of them. Their rational rank is N−1: twice the parity matrix is all-ones minus the nonsingular Hadamard sign matrix, and its zero row gives equality with the rank lower bound N−1. The algorithm is near input-linear on them, versus Θ(N³) actual degree-oriented exact count work. A padded version with a parity core of order Θ(n^(3/4)) and isolates gives m=Θ(n^(3/2)) and the same gap relative to core size; the dense no-twin example already separates the promises directly.

## Deterministic recovery from a sparse list input

Maintain an independent list of t actual rows of A and t pivot columns whose t×t restriction is invertible. Start at t=0. For each row i solve the unique coefficients u_i∈F_p^t representing its pivot bits in this basis. For each column j, form v_j from its t bits at the selected basis rows. The tentative predicted row is u_i·v_j. Its values can include residues other than 0 and 1 for p>2; these must not be overlooked.

Count the frequencies b(v) of column labels and compute the exact additive transform bHat(z)=Σ_v b(v) ζ^(z·v), with ζ a primitive pth root of unity. For each row i the number of predicted zeros is

    Z_i = (1/p) Σ_(a∈F_p) bHat(a u_i),

by orthogonality. Now check that on every listed adjacency position the predicted bit is exactly one, and that the count of all predicted nonzero positions equals the actual degree (n_R−Z_i=d_i). These two facts certify every unlisted entry zero, so the whole row is exact, not merely a sketch. If some row fails, its coefficient solution on the pivots was unique, so it is an independent new row. Add it and maintain Gaussian row elimination on the explicitly selected rows to find an additional pivot column. At most d independent additions occur, and at t=d all rows must match.

The elementary p-way butterfly computes the exact transform in O(t p^t) ring operations for fixed p. Pivot systems, membership lookups and listed-bit scans cost (n+m) poly(t,log n) per round. In the logarithmic-rank regime, all t dependence outside p^t is polylogarithmic. For arbitrary unknown ranks, stop if t exceeds ceil(4 log_p(n+1)), and use the direct enumerative Õ(n^4) exact method; when the fallback occurs p^d dominates n^4. Thus Õ(n+m+p^d) is a uniform bound and includes rank recovery; one may use a stronger general fallback instead. Rank of a submatrix never increases, which is useful for witness extraction.

All Fourier computations for fixed p use the exact ring Z[ζ]=Z[x]/(1+x+...+x^(p−1)). A polynomial of fixed degree p−2 with signed integer coefficients represents each number. Multiplication and addition cost only polylog bits in this regime, and inverse transform divides coefficientwise by p^t where the result is known integral (for convolutions of ring-valued inputs). Fourier formulas never test approximate complex numbers. The zero count formula returns an actual integer by the p character sum. The relevant ring coefficient magnitudes are n^O(1), since p fixed and dimension logarithmic, with polynomially many terms each of polynomially bounded magnitude.

## Scalar fourth moment without the quadratic table of type pairs

After exact factorization, let a(u) be the integer frequency of left row coefficient labels, N_L=Σ_u a(u), and set s_u=N_R−bHat(u). Because every u_i·v_j is 0 or 1, ζ^(u_i·v_j)=1+(ζ−1) A_ij. Multiplying and summing over j gives for any observed row labels u,v their integer codegree

    (s_u+s_v−s_(u+v))/(ζ−1)^2.

Expand the numerator's square and weight by a(u)a(v). Its exact all-ordered-pairs sum, including diagonals and repeated labels, is

    2 N_L Σ_u a_u s_u² + 2(Σ_u a_u s_u)²
    + Σ_w (a*a)_w s_w² − 4 Σ_u a_u s_u (aRev*s)_u,

where * is convolution over F_p^d and aRev(x)=a(-x). To check the last term, (aRev*s)(u)=Σ_v a(v) s_(u+v); both mixed terms are equal by swapping u,v. Compute the two convolutions by exact Fourier transform, multiply pointwise and inverse-transform, with O(d p^d) ring operations rather than materializing p^(2d) codegrees. Divide the result by (ζ−1)^4: it is an integer scalar multiple of that nonzero fixed ring element, so compare any nonzero representation coefficient to obtain the quotient and verify all coefficients if desired. The quotient is F=||AAᵀ||_F² over the integers.

Using actual left and right degrees, the count is

    (F−Σ_i d_i²−Σ_j d_j(d_j−1))/4.

The division by four follows by deleting diagonal row pairs and choosing two distinct shared columns for each unordered row pair. To recover a witness, enforce each of at most three chosen required vertices by inclusion–exclusion over their vertex deletions; split the remaining vertices by halves and test whether the constrained count decreases when a half is deleted. Continue until four distinct vertices are found. All calls use submatrices (or the relevant induced subgraphs of the double cover), so the rank bound and runtime survive. The number of calls is O(log n).

## Complementary rational rank route

For exact rational rank r=polylog n another simple deterministic algorithm runs in soft-O(n+m) bit time. Starting with no selected rows, produce their orthogonal rational residual vectors w_l by Gram–Schmidt. Evaluate inner products with each new w_l on all actual rows by scanning each listed one once, and update exact squared residual norms d_i−Σ_l |<A_i,w_l>|²/||w_l||². A positive residual norm supplies an independent new actual row. There are r rounds. Producing w_l from its chosen input row and previous projections costs O(nr) per round. The resulting rank factors A=UV compute tr((AAᵀ)^2)=tr((UᵀU V Vᵀ)^2) in O(nr²+r³) scalar operations. At each stage the rational projection entries have polynomial bit sizes in r log n, since the projector uses inverses of Gram matrices of actual selected binary rows; by Cramer's rule and Hadamard bounds their numerator and denominator determinants have O(r log(n+2)) bits. Orthogonal residual vectors are row minus such a projection, the norm entries obey the same polynomial bit bound, and all scalar intermediates have polylog bit cost for polylog r. Witness and degree corrections are unchanged. This standard low rational-rank route is not the finite-field character result: the parity matrices above have high rational rank.

## Primary comparisons and replay

[Cheung–Kwok–Lau, JACM 2013](https://arxiv.org/abs/1203.6705) already gives randomized near-input-linear rank-basis operations; we do not claim a new general rank-computation exponent. [Powers of low rank sparse matrices](https://www.sciencedirect.com/science/article/abs/pii/S0304397525000209) and classical rank factorization compute powers over the **input field**, which do not recover an exact integer cycle count from low rank modulo a single fixed p. [Vassilevska Williams et al., SODA 2015, Lemma 4.1](https://doi.org/10.1137/1.9781611973730.111) gives the general exact C4 count bound O(m^((4ω−1)/(2ω+1))) via different sparse algebra, while O(n^ω) gives dense Gram counting. [Burkhardt–Harris](https://arxiv.org/abs/2303.06090) gives the deterministic exact degree-oriented adjacency algorithm with work O(Σ_edges min(endpoint degrees)); its implementation work really is Θ(N³) on dense parity-dot graphs. These are primary comparator bounds, not universal lower bounds. The proof does not establish literature priority or a new unrestricted C4 exponent. It integrates exact deterministic sparse certification with a scalar transform count under a fundamentally different input parameter from the near-reference tiers.

Run python3 -B replay.py and diff against VERIFY.log. It uses exact cyclotomic arithmetic for both tested fields, an independent literal codegree oracle and orthogonal rational count, and tests recovered literal witnesses. The code is a small semantic oracle, not an optimized runtime benchmark. No Lean assumption or formalization is asserted.

Independent double-cover control: `python3 -B double_cover_control.py`
enumerates unoriented cycles directly in undirected simple graphs and
compares twice those counts with the exact finite-field algorithm on
the double cover, over three primes. It checks the combinatorial boundary,
not a new time lower bound or a Lean formalization.
