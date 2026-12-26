# Stable deficit 18: close the lone inward order-17 branch

## Statement

For every n≥35, every oriented n-tree consisting of a hub p, its outgoing leaf, d−1 inward singleton branches (d=n−18), and one inward-attached order-17 oriented tree B, embeds in all tournaments of order 2n−3. The protected repair below handles B with at least seven leaves (in fact six if using the smaller variant described at the end); the already sealed few-leaf and one/two-internal-vertex cases complete the rest. This is **not** a rootless B17/33 capacity theorem and does not settle the outward residual.

Use the verified uniform order-11 capacity 21 from the [immutable lone-branch cap archive](https://github.com/derekblair/math-proofs/tree/ce85263d67a2545e820c7c72e8474ddf63d0a453/research/sumner-order26-lone-inward) (also explicitly listed in the earlier independent [order-15/host-28 atlas](https://github.com/derekblair/math-proofs/pull/234)). For a large neighborhood use [Ai–Lian, Theorem 1](https://arxiv.org/pdf/2608.11667#page=1), which is stated for **every** oriented tree of order b≥2, unavoidability at most ceil((18b−23)/7). At b=17, this is ceil(283/7)=41. The theorem's proof explicitly treats the bi-arborescence case separately before the rest (PDF page 8). There is no dependency on any asserted sharp order-17 theorem.

## Host and pivot choice (including terminal sink)

Let z be the terminal sink if one occurs (unique), and in that case remove z from the working tournament T and reserve it as the hub's outgoing leaf. Otherwise T is the entire host. Thus Q=|T| belongs to {2n−4,2n−3}. Choose p at maximum indegree m in T, so m≥ceil((Q−1)/2)=n−2. Let S=N⁻_T(p), |S|=m. In the sinkless case reserve any one out-neighbor z of p in the original host, which exists and cannot belong to S. We allow this z in score estimates of T but never use it as a B vertex. With a terminal sink removed, z is outside T throughout.

If m≥41, use the unconditional B17 bound in S. This covers all n≥43 symbolically since n−2≥41 there. Once B is placed, at least m−17≥n−19=d−1 distinct remaining members of S seat the hub's incoming singleton leaves; the prescribed attachment root is one of the embedded vertices of B and automatically points to p. We may now suppose n≤42 and 33≤m≤40; thus Q≥66.

## Elementary low-score bound

Call a vertex low if its indegree in T is ≤16. Let K count low vertices in T. The total deficit from maximum m is Qm−Q(Q−1)/2, giving

    K(m−16) ≤ Qm−Q(Q−1)/2 ≤ 66m−2145.

The second inequality holds since increasing Q by one changes the middle expression by m−Q<0 whenever Q≥66. Moreover

    (m−16)(2m−52) − (66m−2145)
      = ((2m−75)^2+329)/2 > 0.

Consequently the number K' of low vertices in S is at most K≤2m−52. No shape-specific score histogram or cross-arc analysis is required.

## Six leaf repairs

Remove six distinct original leaves of B other than its marked attachment root; at least seven leaves guarantee they exist. The remaining tree B0 has order 11 and is connected, and all six removed leaves have parents in B0 (a nontrivial tree of order ≥3 cannot have adjacent leaves). Set E=m−21. Take a median order of the low vertices of S, and exclude its first min(K',E) members from the B0 embedding. If K'≤E, no low vertex can be a parent image. Otherwise, for a retained low vertex at zero-based index j≥E, the prefix feedback of this median order ensures at least ceil(j/2) earlier predecessors, and at most j−E earlier vertices are not excluded. Hence it has at least E−floor(j/2) predecessors among the excluded vertices. Since j≤K'−1 and K'≤2m−52=2(E+1−6), this is at least six. The prefix feedback follows by moving the vertex to the front of the relevant median interval.

At least m−E=21 members of S remain after the exclusion, so use the validated order-11 cap to embed B0 there. Reattach the six trimmed leaves greedily, in any order, never using p or z. For an inward leaf with a low parent image, the six excluded predecessors of its parent cannot be B0 images, p, or z, and at most five of them have been used by previous leaf repairs. For an inward leaf with a nonlow parent, indegree in T is ≥17 and at most 10 other B0 images, 5 previous repair images, and the reserved z could be incoming occupied vertices. **The hub p is not another such predecessor:** every B0 image lies in S=N⁻(p) and therefore points to p. This leaves a free seat. For an outward leaf, every T vertex has outdegree at least Q−1−m≥25; at most 10 other B0 images, 5 repaired leaves, p and z are excluded (17 in total), again giving a free seat. This applies even if parents repeat.

Only up to 17 vertices of S have been occupied by B, regardless of whether repaired leaves were chosen inside or outside S. Place the d−1 inward singleton leaves in the remaining vertices of S, possible since m≥n−2, and use z as designated. This completes the construction.

## Ledger and optional exact check

The previous disjoint lone-B17 remainder had 13,291,982,357 rooted signed shapes across ℓ=7..14. The leaf-marked multiset recurrence independently counts these by leaf stratum: 4,883,808,592 / 4,544,265,018 / 2,633,484,756 / 967,626,018 / 226,313,416 / 33,327,878 / 3,000,572 / 156,107. The outer stable unique-mark and sign argument identifies these with unrooted strict reversal classes, as in the [deficit-18 partial predecessor](../sumner-deficit18-stable-compressed-direct/PROOF.md). Adding them to 141,724,773,275 gives **155,016,755,632** of **155,109,870,253** stable qualifying classes, leaving exactly the outward proof debt 93,114,621. Neither a proof of that outward sector nor end-to-end Lean enters this packet.

The separate exact concave-hull checker goes beyond what is needed: it enumerates n35..42 and both working Q, candidate m, K and feasible deficits R, assumes all possible pivots fail, and tests the allowed upper envelope of cross-arc counts. Across Q in increasing order the feasible arithmetic profiles are 6125, 5205, 4366, 3601, 2921, 2320, 1794, 1350, 973, 675, 433, 261, 136, 59, 18, 1 =30,238. In fact no profile survives even the necessary mean allowed-score test. This replay corroborates, but does not replace, the simple max pivot argument. Execute `node score-hull.js | diff - REPLAY.log` and verify source with `sha256sum -c SOURCE.sha256`.

Variant: trimming five nonroot original leaves and using verified B12/22 instead gives E=m−22 and the same threshold 2(E+1−5)=2m−52, so works from six leaves. A published alternative to Ai–Lian is Dross–Havet's general bound ceil(21b/8−47/16), giving 42 at b=17: use the easy case m≥42 (all n≥44); the low algebra remains valid with m≤41 and outdegree lower bound ≥24. No new smaller-cap claim is made.
