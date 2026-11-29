# Exact four-cycle counting in adjacency lists with a small Hamming cover

**Theorem.** Let G be a simple bipartite graph given by ordinary adjacency lists, with n total vertices and m edges. Suppose the neighborhoods on one specified shore fit into k Hamming balls of radius r over the other shore; i.e. some k unknown reference subsets have symmetric-difference distance at most r to every row. The centers, cluster memberships, and compressed representation are not supplied. Given r, there is a deterministic exact algorithm in soft-O(k(m+n)+nr²) bit time to count unoriented C4s, and if one exists, produce an actual four-vertex witness. It works regardless of column degrees or column redundancy. A finer run-dependent bound for counting alone is soft-O(t(m+n)+Σ_i e_i²), where t≤k is the number of recovered representatives and e_i is the actual residual length of row i. The bound is for a promised class, not the unrestricted C4 exponent question. If either shore may satisfy the promise but is unstated, interleave both algorithms until one returns.

## Automatically find usable references

Process rows in nondecreasing original degree. For each row choose any already selected representative within Hamming distance 2r, or add itself as a new representative if none exists. Distinct selected representatives are at distance >2r, so they cannot belong to the same original cover ball: fix any assignment of rows to original centers and apply the triangle inequality. Thus at most k are selected. Representatives are always actual input rows, and a row is never assigned to one of greater degree. Use sorted input lists and binary membership to compute distance via scanning the smaller list and using degrees. Cost Õ(tm) for these tests and Õ(n+m) preprocessing. After assigning a row, obtain its signed symmetric difference by a sorted merge, whose scanning complexity is Õ(m+n) in total (each reference has at most the assigned row's length). The signed residual E has e_i≤2r entries per row, and their total e≤2m even if r is large.

## Contract the Gram norm without constructing the dense Gram matrix

Write A=UV+E, where U encodes the single chosen representative per row (one 1 each) and V contains the t representative binary rows. Let a(i) denote row i's representative and t_a its cluster size. Define

    K=VVᵀ, R=EVᵀ, F=UᵀE, J=UᵀR,
    X=UKUᵀ, Y=RUᵀ, Z=EEᵀ.

Then AAᵀ=X+Y+Yᵀ+Z. The Frobenius dot product expansion, using symmetry of X and Z, is

    ||AAᵀ||² = ||X||² + 2||Y||² + 2<Y,Yᵀ> + 4<X,Y>
               + 2<X,Z> + 4<Y,Z> + ||Z||².

All seven scalar terms avoid dense n×n storage:
* ||X||² = Σ_ab t_a t_b K_ab².
* ||Y||² = Σ_ib t_b R_ib².
* <Y,Yᵀ> = Σ_ab J_ab J_ba.
* <X,Y> = Σ_ab K_ab t_b J_ab.
* <X,Z> = Σ_ab K_ab (FFᵀ)_ab.
* <Y,Z> = Σ_ib R_ib (EFᵀ)_ib.
* ||Z||² = ||EᵀE||², from cyclic trace or expansion of all four indices. Accumulate EᵀE by enumerating ordered pairs of entries within each residual row including the diagonal, and sum squares of the accumulated entries.

K takes Õ(tm+t²) by prototype set intersection, R Õ(te+nt) by scanning each row residual against every prototype, and F and J take Õ(e+nt). Compute FFᵀ by streaming nonzero column entries of F (at most t per column), with work Õ(te+t²). Compute EFᵀ by iterating row residual entries, binary membership lookup in each F row and scalar accumulation, in Õ(te+nt). The final signed wedge dictionary uses Õ(Σ_i e_i²) work. Deterministic balanced dictionaries or sorting suffice. Since e≤2m and t≤n, this proves the claimed time. Signs matter: corrections include deletions as well as additions and must not be clipped. Intermediate counts are polynomially bounded in n, so all coefficients have O(log n) bits.

For actual binary A, diagonal (AAᵀ)_ii=d_i. Off-diagonal codegrees c_ij contribute binom(c_ij,2) for i<j. Therefore the exact integer answer is

    (||AAᵀ||² − Σ_{i on left} d_i² − Σ_{j on right} d_j(d_j−1))/4.

The formula handles isolates and zero rows. Each scalar uses the actual degree counts, not approximate prototype degrees.

## Witness extraction

For up to three required vertices T, use inclusion–exclusion over deletions of subsets of T to count cycles containing every vertex of T. Start with T empty and positive total. Binary-search on the remaining vertices for one more vertex in any such cycle: for each half candidate set S, test whether the count constrained by T decreases upon deleting all of S. A decrease is exactly existence of a T-cycle touching S. Choosing the half not ruled out maintains existence. After selecting four distinct vertices a C4 among them is guaranteed; adjacency-check it. At most O(log n) scalar-count invocations including the constant-factor inclusion–exclusion branches. Induced subgraphs preserve the same k,r upper bound (restrict all unknown centers to remaining columns and remove unwanted rows) and have no larger m,n. This is not a claim that explicitly listing every witness is as cheap.

## Matched comparison

Burkhardt–Harris [arXiv:2303.06090](https://arxiv.org/abs/2303.06090) gives deterministic exact general counting in O(Σ_{uv in E} min(d_u,d_v)) and linear auxiliary space. At m=Θ(n^1.5) and k,r≤n^0.25 this algorithm instead has worst-case bound soft-O(n^1.75) on the promised inputs. In particular there is an infinite family in that regime where the explicit degree-oriented adjacency counter really spends Θ(n²) and neither shore has identical neighborhoods: take n0=q⁴ vertices on each side, q groups of left rows by residue, disjoint prototype sets of size q² on the right, and flip exactly the column of each row's own unique index. Prototype edges have left degree Θ(q²) and right degree Θ(q³), hence their degree-oriented work totals Θ(q⁸)=Θ(n0²). Rows of a group differ in distinct flipped entries, and between groups prototypes differ on 2q² entries. Columns within a prototype group differ in their one flipped row; columns outside prototypes have unique singleton neighborhoods; across prototypes the large group memberships differ in q³ vertices before flips. Thus exact-twin compression of either shore alone does not apply. This is a matched positive separation from a concrete published exact strategy, not a claim this easy-to-describe family always needs quadratic time or that every same-promise solution is slower.

For arbitrary sparse graphs the general algebraic bound from [Vassilevska Williams et al., SODA 2015](https://doi.org/10.1137/1.9781611973730.111), as cited in [Dudek–Gawrychowski, ISAAC 2020](https://doi.org/10.4230/LIPIcs.ISAAC.2020.23), is O(m^((4ω−1)/(2ω+1))) for square matrix-multiplication exponent ω; use this as a general upper comparator, not a per-instance lower bound. [Computation-Friendly Compression of Matrices §4.4 and §7.4](https://arxiv.org/abs/2610.35362) surveys/composes row-reference matrix products and even gives the entrywise expansion for two references plus a sparse dot. The work here is distinct in obtaining a deterministic reference cover from adjacency lists alone under a geometric promise and taking only the seven scalar terms (avoiding either explicit or output-compressed matrix product), plus exact witness extraction. No claim of literature priority without a deeper survey. The near-saturation signed-bucket prior research is not required; these graphs can contain many cycles and do not need a near-design deficit certificate.

Run python3 -I replay.py (Python 3.8+) and compare VERIFY.log. Independent brute codegree oracle checks 500 signed residual instances, and 60 witness cases. The replay is a semantic control, not a prototype benchmark against the degree-oriented implementation; Python uses built-in hash sets whereas the proof uses deterministic dictionaries/sorted lists.

The additional `python3 -I exhaustive_small.py` test exhausts all 4,096
3-by-4 binary adjacency matrices, checks all 20,480 counts across five
radii by enumerating rectangles directly, and checks every positive
matrix's returned witness. It does not establish literature priority
or the asymptotic model beyond the written proof.
