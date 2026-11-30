# Extension: arbitrary ownership and independent vertex orders

The faster algorithms in PROOF.md do not actually require the smaller endpoint as an edge key. Choose **any one fixed endpoint to own each edited edge**; it must own all its repeated changes. Fix a total rank order r on the vertices. For the grouped algorithm assume all edits owned by u appear contiguously, in increasing order of r(u). Neighbor order within the group can be arbitrary. The algorithm below gives the same exponent and inversion-adaptive extension even when *neither* endpoint consistently precedes the other in r. On an edge with no updates the owner can be assigned arbitrarily.

## Three-product identity and block lift

Write D[x,y] = B[x,y]−A[x,y] if x owns {x,y}, and 0 otherwise, including the diagonal. Thus D+D^T=B−A; this D is a nonsymmetric owner-oriented increment matrix, not the entire symmetric delta. Before the u group starts, the row at u is the fixed matrix row
`C[u,w]=A[u,w]+[r(w)<r(u)] D[w,u]`.
The opposite edge {w,v} has no change during the u group as long as w,v are not u. Its frozen weight throughout that group is
`A[w,v]+[r(v)<r(u)] D[v,w]+[r(w)<r(u)] D[w,v]`.
For w=u the formula need not be its actual weight, but the summand is zero by the diagonal of the u row. The w=v term is zero by the diagonal of A and D.

If J is any matrix of vectors over witness vertices, each row x is labeled by its owner u_x. Define L(J)[x,w]=[r(w)<r(u_x)]J[x,w]. Define
`F(J)[x,v]=(JA)[x,v]+[r(v)<r(u_x)](JD^T)[x,v]+(L(J)D)[x,v]`.
This is exactly the required dot against the frozen opposite edges for any rows J supported away from u_x, from three ordinary matrix products and a masked sum. The baseline coefficient is F(C)[u,v] where u_x=x. Its three products are square. Earlier edits in the u group add their cumulative signed row H separately, and its contribution is F(H)[u,v]. Stack the block-boundary cumulative rows as before, recording each row's owner; now compute three stacked products instead of one. Each within-block residual update contributes one signed scalar times the displayed frozen weight, evaluated in O(1). If there are L nonzero boundary rows, materialization and output are still O(nL) and L≤t/s; all prior bounds are unchanged.

For dense t=Theta(n²), the exponent remains (13−sqrt(7))/4≈2.588562 with the same characteristic-zero rectangular backend. Arbitrary rational weights and any repeated edits remain supported without structural product support promises.

## Lexicographic ordered stars with arbitrary ownership

Fix a second total vertex order rho, independent of r. Sort by (owner rank r, non-owner rank rho). Edits to the same pair may be repeated consecutively. Within u, the earlier cumulative history for the query on v equals the D row restricted to w with rho(w)<rho(v). Changes on the same queried edge contribute zero due to the opposite-edge diagonal. Define T(M)[w,v]=[rho(w)<rho(v)]M[w,v]. Then the within-group term is
`(D T(A))[u,v]+[r(v)<r(u)](D T(D^T))[u,v]+(L(D) T(D))[u,v]`.
These are three more square products. Together with the baseline this gives the O(n²+t+MM(n,n,n)) result on the larger class, still MM-equivalent by the tripartite subclass.

## Adaptive swaps including equal third-edge owner

For either owner key k=r(u), or lex owner+neighbor key k=(r(u),rho(v)), define I_k to count only inverted event pairs j<i with intersecting distinct edges. The proof in PROOF.md goes through with one new case: in the conceptual insertion sort, if the third edge g has k_g=k_j, precisely its older events (index strictly less than j) are already applied. If k_g<k_j use original prefix strictly before i, and if k_g>k_j use initial A. No case requires enumerating disjoint inversions or taking a maximum over timestamps. This proves the same O((t+I_k)log(t+2)) surcharge over grouped algorithms on arbitrary labeled histories. An arbitrary owner key can create both equal-key and later-key third edges; do not use the simpler min-endpoint formula in this general model.

The compatible replay is `python3 verify-owner.py`. It checks every owner choice on a three-vertex graph crossed with 243 ordered repeated-edge histories (1,944 in total), uses nonidentical owner and neighbor orders and exact rational n=3–10 tests, and specifically checks a third edge whose owner equals the earlier crossed event with updates before **and** after that event. These tests do not instantiate the asymptotic backend. The prior-scope and no-priority caveats from PROOF.md apply.
