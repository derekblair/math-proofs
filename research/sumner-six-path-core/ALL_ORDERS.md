# The Sumner bound for every six-vertex caterpillar spine

**Theorem.** Every tournament on (2n-2) vertices contains every oriented (n)-vertex caterpillar with exactly six nonleaves (a path of length five after deleting all leaves), for every (n). This includes arbitrary orientations of both the spine and the leaf edges. It does not make the same claim for non-path cores, larger mixed-sign spines, or all trees of order (n).

Use the existing [finite symbolic reduction](PROOF.md). The maximum-forward windows leave 98 capped vectors in five support profiles. Each cap of three represents an arbitrary larger positive bundle of the same type. The five profiles and the conditions on their unbounded lifts are checked from the actual vectors by the replay below. For (n ≤ 12), use the result for all oriented trees of order at most thirteen in the [small-order preprint](https://aixiv.online/abs/2611.03355). For (n ≥ 13), the 1+4 and 2+3 plain directed-leg groups are settled in [the reduction](PROOF.md), and the additional incoming leaf at the short source is settled in [the terminal proof](TERMINAL.md): that short-source argument uses only (x,y ≥ 2), not (n=21). It remains to prove the two profiles with support mask 49 at all orders.

## Complete treatment of the extra outward bundle

Use the [terminal notation and embedding construction](TERMINAL.md): (x ≥ 2) inward leaves at the sink; outward counts (z,w,y ≥ 1) at the short source (b), the second long vertex (j), and the long source (d); (t=y+w+z), (n=x+t+6), (Y=max(y,z)). In word 1 we have (z=1), so the extra short-source condition (2x+t-2z ≥ 5) for the crossing is automatic. Word 3 has no extra condition. Write (D) for maximum outdegree. The endpoint-removal proof in the terminal note still applies, and otherwise

    D ≤ 2(x+t−Y) + 7.

Consequently a maximum-outdegree image of (j) has at least (2Y+2) predecessors, enough for the outstar consisting of (d) and its (y) leaves. This does not depend on any lower bound on (D) beyond the choice of that image.

If (D ≥ 2(x+z)+6), the other component, on (x+z+4) vertices, fits in the out-neighborhood by the four-internal-vertex result. There are at least (w) unused successors because (D ≥ n-1=x+t+5). Thus the split at (j) works whenever this degree threshold holds. In particular, if (y+w ≥ x+z+1) then (n-1 ≥ 2(x+z)+6), so this covers that parameter regime for every host.

In the cases below, either invoke this split or show (|H|>Q), where (H) is the set of outdegrees at least (t+5) and (Q=ceil(t/2)+7-x). This is exactly the sufficient crossing threshold in the terminal note, since

    |H| − 3 + ceil((2x + t − 1)/2) > t + 4  ⇔  |H| > Q.

For any bound D ≤ M, averaging gives

    |H| ≥ (x + t + 5)(2x + 1) / (M − (t + 4)).

When the denominator is nonpositive such a host is impossible, since the mean is (x+t+4.5). If the maximum indegree is low, the all-high argument of the terminal note works directly.

* **(x ≥ 3).** In the remaining regime (y+w ≤ x+z), so (2Y ≥ 2z ≥ t-x). The endpoint-removal upper bound on (D) gives a denominator at most (3x+3). Therefore (|H| ≥ (7/12)(x+t+5)), using ((2x+1)/(3x+3) ≥ 7/12). Subtracting (Q ≤ t/2+7.5-x) gives a strictly positive lower bound ((t+19x-55)/12).
* **(x=2) and (y+w ≤ z).** Write (δ = y+w-z ≤ 0). The endpoint upper bound gives a denominator at most (7+δ ≤ 7). Then (|H| ≥ 5(t+7)/7 > t/2+5.5 ≥ Q) since (t ≥ 3).
* **(x=2) and (1 ≤ y+w-z ≤ 2).** If (D ≥ 2(x+z)+6) use the split across its actual neighborhoods. If not, (D ≤ 2(x+z)+5), so the averaging denominator is at most (5-δ ≤ 4). Then (|H| ≥ 5(t+7)/4> t/2+5.5 ≥ Q).
* **(x=2) and (y+w-z ≥ 3).** The unconditional split regime above applies.

Thus the two remaining support profiles are settled for arbitrarily large leaf multiplicities, with no height cap on the proof. Combined with the other three terminal profiles and the certified lifts, this proves the theorem.

## Reproduction and scope

From this directory, `sh replay.sh` still checks the order-21 census as a regression, and now asserts the exact support shape of all 98 capped vectors needed in the unbounded proof. The numeric cross-check in `all_orders.js` is a smoke test of the analytic inequalities, not the proof for large multiplicities. The host construction and the finite window decoder are not yet Lean-verified. No literature-priority claim.
