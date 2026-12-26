# General finite-rank strengthening of block-star odds

This is a written auxiliary theorem for the full 1/3–2/3 project, not a solution of that conjecture. Rank coupling itself is not claimed new: see Virtanen, arXiv:2610.25227v1, for the substantially stronger inclusion coupling and Chan–Pak inequality.

Let a have d strict predecessors in the all-after cell of the block-star table (the imposed relations a<all U marked probes do not change its predecessor set). Write n for total size and N_k for the number of extensions in this cell with k elements before a. Set X=k+1.

**Explicit normalized shadow injection.** Let T_j be the involution on linear extensions swapping adjacent positions j,j+1 if incomparable, otherwise fixing them (zero-based positions). Take a source sequence with a at position k+1 and choose any i≤k whose element is not a strict predecessor of a. Apply T_i,T_{i+1},...,T_k. The token at each next position is outside the predecessor ideal: on a swap it is the previous token, and on a nonswap it is a successor of that token, hence still outside the ideal. At position k the token is before a and is not a predecessor, so it must be incomparable with a and the final swap moves a to k. With i retained, the map is injective because each toggle is an involution. Thus
 (k+1-d) N_{k+1} ≤ (k+1) N_k.
Indeed, if restricting sources to a family of before-a ideals, images have a prefix ideal obtained by deleting a single member outside the predecessor ideal; the same inequality with the lower shadow holds. In particular the sequence N_k / choose(k,d) is nonincreasing for k≥d. This is an elementary independent route to the normalized rank statement, not a replacement for the full inclusion coupling of Virtanen.

Consequently the law of X is a mixture of prefix distributions W_R, d+1≤R≤n-U, with weights choose(X-1,d) for d+1≤X≤R. Proof: normalized counts have a decreasing nonnegative sequence; write it as a sum of step functions, then normalize each weighted prefix. The upper support follows because all U probes follow a.

Let s_i≥1 be block sizes, U=sum s_i. From RankTiltedOdds.md the odds are at least M_U / prod M_{s_i}, with M_s=E F_s(X), F_s(X)=X^(rise s)/(n-X)^(fall s). Every F_s increases in X. On a prefix W_R write m_s(R)=E_W F_s(X); these are increasing in R because increasing R appends one larger point to the previous weighted distribution. If c=min_R m_U(R)/prod m_{s_i}(R), mixture and Chebyshev association of increasing functions on a line imply M_U≥c E_R prod m_{s_i}≥c prod M_{s_i}. Thus the finite minimum is a rigorous scalar bound.

**Closed-form prefix lower bound.** Let H_s=E_W X^(rise s)=(d+1)/(d+s+1)*(R+1)^(rise s), by the hockey-stick binomial identity. Tilt W_R by X^(rise s) to obtain nu_s. Its mean is mu_s=(d+s+1)/(d+s+2)*(R+s+1)-s. For U≥s, nu_U/nu_s is increasing in X. The mean difference is (U-s)(R-d-1)/[(d+s+2)(d+U+2)].

Put g_s(X)=1/(n-X)^(fall s). Then g_U≥prod g_{s_i} pointwise; positive association under nu_U gives E_nuU g_U≥prod E_nuU g_{s_i}. Moreover g_s(X)/(1+X/n) is increasing on the allowed range (each factor increases, and the ratio of the first factor to 1+X/n is increasing), so under the monotone likelihood ratio tilt E_nuU g_s/E_nus g_s ≥ E_nuU(1+X/n)/E_nus(1+X/n) = 1+(mu_U-mu_s)/(n+mu_s). This follows by Chebyshev under nu_s tilted by 1+X/n.

It follows that for every R
 m_U/prod m_s ≥ [prod(d+s_i+1)/((d+1)^(r-1)(d+U+1))]
 * [(R+1)^(rise U)/prod (R+1)^(rise s_i)]
 * prod_i [1+(U-s_i)(R-d-1)/((d+s_i+2)(d+U+2)(n+mu_{s_i}))].
Taking the minimum over the finite support gives a strictly stronger finite-size bound than the dimension-free constant for every r≥2. No independence between probe groups is required. For two singleton groups this reproduces and extends FinitePivotRate.md from d=0 to arbitrary predecessor count d.

For fixed d and fixed sizes, on R of order sqrt(n), the *exact* weighted prefix ratio divided by the dimension-free constant is 1+A/R+B R/n+O(1/n), with A=sum_{i<j}s_i s_j, B=sum_i s_i (U-s_i)/[(d+s_i+2)(d+U+2)]. To see this expand the rising-factorial ratio, and uniformly expand g_s=n^(-s)(1+(s X+s(s-1)/2)/n+O((R+U)^2/n^2)) under nu_s. The exact relaxed-prefix minimum on this scale has normalized excess 2 sqrt(AB/n)+O(1/n), at R asymptotic sqrt(An/B). This is a local asymptotic statement on the sqrt(n) scale, not a claimed optimal realizable poset constant.

**Verification scope.** Exact hosted JS exhaustive extension replay on 1200 seeded random natural-labelled posets n=4..8: 7195 pivots, 30164 adjacent count inequalities, 3516186 explicit forward/reverse toggle operations. 14419 rational prefix ratio comparisons (n=4..65, d up to 7), two singletons; further 12557 closed-form multi-block comparisons including the exact moment and tilted mean identities, with replay in general-finite-rank-odds.cjs. These are checks of written proofs, not Lean kernel verification. Bakkie attach was interrupted twice and the environment was subsequently marked unavailable; no completed Neon or fresh actual Google search on this wake. Indexed primary arXiv inspection: https://arxiv.org/abs/2610.25227 and https://arxiv.org/html/2609.30888v2. Full conjecture and hard BFT Case D remain open; the rank correction alone does not settle them. No priority claim.
