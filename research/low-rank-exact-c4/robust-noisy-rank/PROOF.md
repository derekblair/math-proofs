# Exact C4 after adversarial row edits of an unknown low GF(2)-rank matrix

Take ordinary bipartite adjacency lists with n total vertices and m edges. Suppose the 0/1 incidence matrix A can be edited to a binary matrix C* of GF(2) rank d by at most r_i arbitrary bit flips in row i, with no cap on edits in any column. The hidden matrix, factor, error support and rank are not supplied. Given row budgets (or no auxiliary data when budgets are uniform), we count C4 exactly and return a witness if positive in deterministic time

    Õ(m+n+n·2^d+min(4^d,S²)+(d+1)² Σ_i r_i²),

where S≤(d+1)Σ_i r_i is the number of actual residual entries of the algorithm's factor, and the squared term may instead use the number of nonzero aggregated residual-label pairs. The interesting regime has d=O(log n). In particular the theorem is input-linear up to logs if m=Θ(n²), d≤log₂ n and uniform r=O(√n); it is also near input-linear when m=Θ(n^(3/2)), d≤(1/2)log₂ n and Σ_i r_i²=O(n^(3/2)). This is a promised input parameter, not an unconditional C4 speed record.

## Recover some sufficiently accurate binary factor

Process actual rows by nondecreasing r_i, maintaining t selected actual rows. These are representatives of a linear span, not nearest single reference sets. For current row i, select it only if its distance to the nearest XOR combination of selected actual rows exceeds (t+1)r_i. Otherwise save a closest combination. If its corresponding true row in C* lay in the span of the true rows associated with these t selections, that same combination of the actual selected rows would differ from the actual current row in at most r_i plus the t earlier error budgets, by subadditivity of Hamming weight under XOR. This is at most (t+1)r_i, contrary to selection. Thus every selection increases the dimension of the true span and t≤d. The selected row represents itself; each other row's saved coefficient vector remains valid after later selections by padding zeroes. The resulting binary C has rank≤t and A=C+E as integer matrices, with E in {−1,0,+1}, signed row support e_i≤(d+1)r_i. It need not recover C* or find an optimal approximate factor.

For exact nearest-codeword distances, give each column j its current t-bit label v_j recording its bits in the selected rows. Let b(v) count these labels and b_i(v) count actual listed neighbors of row i at that label. For coefficient label u, predicted bit C_ij is parity(u·v_j); therefore its Hamming distance to the actual row i is

    (n_R − Walsh(b−2 b_i)(u))/2.

A d-dimensional Walsh transform here is computed by the standard exact add/subtract butterfly (at time of the query the dimension is t). This gives the complete set of 2^t distances in Õ(2^t+degree(i)), choosing an exact minimum. Labels/frequencies need an O(n+m) scan after each new independent row, at most d times, so recovery is Õ(m+n+n·2^d). Finally store the actual signed residuals. Group column indices by final label; for each row walk all labels then enumerate only groups giving parity one. Resulting C-edge output size is at most m+S, so this costs Õ(n·2^d+m+S), including difference computation.

For unknown uniform r use zero and all dyadic radii up to n, time-sliced until one complete exact job returns. Every job computes exact counts regardless of its declared noise budget; the correct guess only bounds runtime. The good radius is at most 2r (or zero exactly). Both bipartite shores may be tried the same way if unannounced. Excessive t may switch to an exact general fallback; in particular when 2^t≥n^4 brute force fits the displayed bound. In witness extraction freeze the candidate budgets and restrict the unknown C* on subgraph calls; deleting rows or columns cannot increase either rank or surviving row budgets. For arbitrary undirected graphs the bipartite double cover divides its C4 count by two if the promise is given for the ordinary adjacency matrix, as in EXACT-RANK.md.

## Seven signed scalar contractions

Write M=CCᵀ, X=CEᵀ, N=EEᵀ, so AAᵀ=M+X+Xᵀ+N. The desired squared Frobenius norm is

    ||M||² + 2||X||² + 2⟨X,Xᵀ⟩ + 4⟨M,X⟩
    + 2⟨M,N⟩ + 4⟨X,N⟩ + ||N||².

Let T=2^t. Let a(u),b(v) count the actual final row and column labels, respectively, and f(u,v)=parity(u·v). All signed transforms use integer addition and the exact division in the parity sum (total minus Walsh)/2. The seven terms are as follows.

1. Compute ||M||² from the exact low-rank scalar identity in EXACT-RANK.md in Õ(T+n). The codegree at labels u,w is c(u,w)=(s_u+s_w−s_(u xor w))/4 with s=n_R−Walsh(b).
2. For each residual row j, aggregate its signed entries by the corresponding column label. Walsh gives X_ij=Σ_h E_jh f(u_i,v_h) as a function of u_i; square and weight by a. Sum over residual rows to get ||X||² in Õ(nT+S).
3. Aggregate entries of E by tag pairs into F(u,v), with marginals F_L,F_R. Then ⟨X,Xᵀ⟩=Σ F(u,v)F(w,z) f(u,z)f(w,v). Expanding each f=(1−χ)/2 yields a quarter of
       (Σ F)^2 − 2 Σ_u F_L(u) Walsh(F_R)(u)
          + Σ_uv F(u,v) Walsh_2D(F)(v,u).
   The last swap comes from χ(u·z+w·v). This can instead be evaluated directly over pairs of nonzero F entries. Use whichever is faster, Õ(S+min(T²,z²)) for z nonzero F entries.
4. ⟨M,X⟩=⟨CCᵀC,E⟩. For each row label u appearing in residual edges, construct w↦a(w)c(u,w) and apply Walsh. Its parity sum at v equals the desired 3-walk count (CCᵀC) on label pair (u,v). Dot only at actual signed E entries. At most n observed row labels, total Õ(nT+S).
5. Set K=CᵀE. For each residual column j aggregate E_ij by row label u_i and transform to represent K_hj as a function of v_h. Its weighted-square sum with weights b is ⟨M,N⟩=||K||² in Õ(nT+S).
6. Compute sparse G=EᵀE by signed ordered within-row wedges (including diagonal), in Õ(Σ e_i²). Then ⟨X,N⟩=⟨K,G⟩ by cyclic trace and symmetry of G. Probe each nonzero accumulated coefficient of G against the K representation from step 5.
7. Finally ||N||²=||G||²; sum its integer squares.

Subtract actual row-degree squares and actual column-degree falling factorials, then divide by four, exactly as in EXACT-RANK.md. To obtain a witness, inclusion–exclusion by required vertices and bisection by vertex removals use only O(log n) calls and preserve the promise. Memory and bit cost fit the claimed work: use deterministic sorted/balanced dictionaries, all signed integers have polylogarithmic bits (graph size polynomial and d logarithmic). Transforms of empty residual rows/columns can be omitted. If a factor C is already supplied as tags, residual-access preprocessing can avoid nT: build an arbitrary balanced index tree over columns and store a GF(2) span of descendant column tags at each node. It has a predicted one in row u iff some basis tag has nonzero dot with u; this permits enumerating predicted neighbors plus all signed differences in Õ(n+m+S). Then only nonempty residual rows, nonempty residual columns, and row labels on residual edges need separate T-size transforms. This optional bound is not needed for the input-linear regimes.

## Strict comparison and scope

Let H be the full binary parity-dot matrix on all GF(2)^d labels, with N=2^d rows and columns. Let D be the binary upper-triangular band with ones on the diagonal and on the next r−1 superdiagonals, for r=floor(√N). Form A=H XOR D. There are Θ(Nr) actual flips, and A's rank is at least N−d since D is invertible. All distinct rows and distinct columns of H are at Hamming distance N/2; after the band corruption they are still separated by ≥N/2−2r. Neither a small exact GF(2) rank nor the small-Hamming-ball-cover algorithm on either shore therefore applies. Both shores have degrees Θ(N) for Θ(N) vertices, so [Burkhardt–Harris's concrete exact adjacency counter](https://arxiv.org/abs/2303.06090) has Θ(N³) oriented work. Here the theorem gives Õ(N²) exact count and witness, including discovering a usable rank factor, on the same ordinary adjacency input. The [general SODA 2015 exact count](https://doi.org/10.1137/1.9781611973730.111) and dense matrix multiplication are general upper comparators, not time lower bounds for this family.

[Parameterized low-rank binary matrix approximation, Fomin et al.](https://doi.org/10.4230/LIPIcs.ICALP.2018.53) studies exact optimal total flips; [Fomin–Golovach–Panolan–Simonov](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.32) studies the column-sum norm (equivalently row budget after transposition), with a randomized approximation scheme. This result does not recover an optimal rank approximation; it exploits a factor-(d+1) gap in allowed per-row error to obtain an actual subproblem for an exact scalar count. The earlier exact-rank algorithm lacks the signed correction and won't yield the same bound on a full-rank noisy matrix. We do not claim priority or unrestricted progress from literature search absence.

Replay using python3 -B replay.py. Exact semantic oracle compares all seven contracted terms to literal dense products and the count to direct codegrees independently. It checks 550 signed heterogeneous fixtures, five explicit band-corrupted high-rank families, and 30 recovered witnesses. No benchmark, Lean verification, or claim beyond these specified graph/counting models.
