# Errata for STRC6/PRIOR_WORK.md (PRIOR_WORK.md itself is left unchanged)
2026-11-28 ~03:00 PST, coordinator recheck (script recheck_d2k1/ext_check.py, results in ext_check.json; brute force for k = 3, 4, 5 and t = 0, 1, 2).

1. **§4.4 item 4, extension of the family to Δ = 2k−2+t.** The claim is correct for the twin variant only. Add t extra degree-2 twins on {u, v} and t extra pendant leaves on each w ∈ W. Then all edges still form a strong clique, the graph stays C_{2k}-free, and the edge count is 2k²−3k+2+(2k−2)t. The margin over the hairy-clique bound (2k−1)(Δ−k+1) is 1−t: +1 at t=0, **0 (a tie) at t=1, i.e. Δ = 2k−1**, and −1 at t=2. Confirmed for k=3,4,5.
   **Correction:** the parenthetical "(or t leaves to each of u, v)" is **wrong**. Leaves ℓ_u–u and ℓ_v–v are at distance 3 in the line graph (u and v are non-adjacent), so that variant is **not** a strong clique. The brute force confirms this: all_edges_strong_clique = False for every k and t ≥ 1.
   The tie at Δ = 2k−1 (a second extremal example besides the hairy clique, i.e. non-uniqueness) is an **unverified observation**. It rests only on this brute force for k ≤ 5 plus the hand argument, and is not part of RESULT_A.
2. **Consistency with VERIFY_A.md §8 caveat 2** ("the extension cannot preserve the +1 margin"): no contradiction. A tie means margin 0. My 02:52 LOG entry calling this a discrepancy was wrong; corrected in LOG.
3. **Notation:** the family is renamed G_k in the versioned copy STRC6/v2_Gk/, because the 2018 thesis uses H_k for the hairy clique.
