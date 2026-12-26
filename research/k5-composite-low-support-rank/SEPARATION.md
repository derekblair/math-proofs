# Strict separation for low-support composite wedge rank

For an actual AB edge row g and active C,D pair, write F_C(g,c)=AC(a,c)BC(b,c), F_D(g,d)=AD(a,d)BD(b,d), H(g,(c,d))=F_C(g,c)F_D(g,d) on actual CD support; S_CD is its 0/1 indicator. All factors here are rational positive on structural support, with denominators at most 2. This is a separation from the earlier two-individual-wedge promise even when the edge pair can be chosen arbitrarily. It is not a general counting lower bound or claim against all other structured models.

## Obstruction without zeros on suitable witnesses

Let S_CD have rank s, no zero rows or columns. Pick s linearly independent indicator columns d_i spanning its column space; every C row has some entry 1 in those columns, since if all were zero its entire row would be zero. Partition C by the first such i. If F_D(:,d_i) never vanishes on AB rows, H restricted to columns (c,d_i) for c in the ith class is invertible diagonal row scaling of F_C restricted to the same C columns; its rank is ≤rank H=r. Adding dimensions across classes gives rank F_C≤s r. Symmetrically, independent indicator rows c_j with F_C(:,c_j) nonzero everywhere imply rank F_D≤s r. Thus all-nonzero cross factors cannot strictly separate low support+low composite rank from the individual promises on these active axes.

If s=1, delete unused C,D labels first; binary rank one with no zero rows/cols implies one full rectangle, since all nonzero binary rows proportional are equal. Delete any AB row having a zero entire F_C or F_D row (no K5 can use it). Then the tensor rows H_g=F_C(g,:)⊗F_D(g,:) show rank H≥rank F_C and rank H≥rank F_D: if a family of first factors is linearly independent and the opposing factors individually nonzero, apply each linear dual functional on the first factor space to a purported dependence and obtain its coefficient times the nonzero opposing factor. This rank-one special case holds even if individual coordinates are zero. The separation below uses rank-two support and localized zero wedge coordinates, not globally dead edges.

## An all-live family with support rank 2 and composite rank 4

Take n gadgets on A,B, each with A_i^0,A_i^1 and B_i^0,B_i^1; actual AB edges are K2,2 per gadget, all unit weights. C consists of C0^0,C0^1 and C1 blocks of n each; D consists of D0 and D1^0,D1^1 blocks of n. CD exactly the two disjoint complete rectangles C0×D0 and C1×D1 (C0 and D1 denote the union of their two bit blocks), all weight 1. E has n index labels. Let S(i,j)=1+[i=j]=J+I, with row/col indices within any listed block. All E edges use S with the index coordinate, ignoring bit/role subblocks.

A_i^a and B_i^b see respectively C0^a and C0^b on C0, with all such weights one; both see all C1. On C1, A0=S, A1=1, B0=1, B1=S inverse entrywise. D0 is seen by all A/B; on D0, A0=S, A1=1, B0=S inverse entrywise, B1=1. On D1, A_i^a sees D1^a while B_i^b sees D1^(1−b), with unit weights. All unlisted edges absent. Common denominator at most 2.

For AB row (A_i^a,B_i^b), if a=b only C0^a×D0 contributes and its H row there is 1, by the D0 reciprocal pair. If a≠b only C1×D1^a contributes and value there is 1, by C1 reciprocity. These are exactly four pairwise disjoint nonempty row support indicators, so rank H=4 and rank S_CD=2. Every support edge lies in a K5: diagonal AB gadgets cover C0/D0 combinations, cross AB gadgets cover C1/D1 combinations; every allowed edge to A or B participates by choosing the partner bit that aligns its given rectangle, and E dense extends any such K4. Also every edge through E has its other endpoint in some K4. All numerical cancellations in this example are exact rank dependencies, not zero sums of positive clique weights.

## No choice of other pair restores the earlier promise

For positive integer n, each nonzero-power entrywise S^(k)=J+(2^k−1)I is full rank over Q (the all-ones eigenvalue is n+2^k−1, and the other eigenvalue is 2^k−1). Zero-free diagonal scalings preserve this.

* Pair AB: A0,B0 diagonal rows give F_C on C1 equal S by independent same-type reciprocal mismatch; A0,B1 cross rows give F_D on D0 equal S. Rank ≥n each.
* Pair CD: fix one c∈C0^0, vary d over D0, and restrict wedge outputs to A_i^0 or B_i^0. The respective n×n submatrices are S and entrywise S^-1, high rank.
* Pairs AC and BC: fix c∈C1 and vary A_i^0 or B_i^0. The counterpart-role wedge rows are nonzero with disjoint support across AB gadgets. The E wedge has full rank from S times the fixed positive edge row of c. For AD and BD fix d∈D0 and the identical argument applies (all A/B to D0 nonzero).
* Pairs AE and BE: fix one e and vary A_i^0 or B_i^0. The alternative AB counterpart produces disjoint support rows. The D0 wedge with the fixed e is full rank by S or entrywise S^-1 with nonzero diagonal scaling.
* Pair CE: fix c∈C1, vary e and restrict wedge A or B outputs to type0. Both matrices are S with nonzero diagonal scaling because edges between C1 and all A/B are positive. Pair DE use d∈D0 analogously.

Thus every actual pair has at least TWO individual wedge ranks ≥n=Θ(√m), exceeding any polylog cap as n grows. No isolated labels or dead support edges can be pruned to dismiss the comparison. The composite method qualifies via AB and CD as desired. Exact controls independently enumerate all fixtures n=1..7 over F101 (denominator invertible), checking support/composite ranks and lower bound for every pair's individual ranks, and literally enumerate and mark every live K5 edge. A modular nonzero minor proves the corresponding lower bound over Q for the fixtures; symbolic proof handles all n.
