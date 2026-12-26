# Two-sided interior forks in three-chain posets

The one-slot result from [ConditionalFrontier.md](ConditionalFrontier.md) is not a generic interior rule, even for the literal majority order. This note gives an exact interior inequality and two finite tests for extending the method. Neither resolves width three.

## What can be transported at an interior cut

Choose any chain cover by three chains A, B, C. In a linear extension suppose the cut is followed by a run of t consecutive A vertices a₁,…,aₜ and then by a B vertex b. This is a location in the reference extension, not a conditioning event. Assume b is incomparable with all these A vertices. Let b₋, c₋ be the last B and C vertices before the run, and a₊, c₊ the first A and C vertices after b. These sentinels are omitted when absent. For the uniform random extension write:

- F for aₜ < b and its probability p;
- U for b < a₊ and b < c₊;
- L for b₋ < a₁ and c₋ < a₁.

On F ∩ U ∩ L the displayed run literally occurs right before b: all earlier members of the three chains are before a₁ and all later members other than b are after b. Move b just before any of the t run elements. All moves are legal, lie in F's complement, and are jointly injective. In fact, the original b goes back just after aₜ; the inserted slot is read from the image. Thus

    t Pr(F ∩ U ∩ L) ≤ 1 − p.

Let u₁,u₂ be the conditional failure probabilities of the upper comparisons in F, and l₁,l₂ the conditional lower failures (0 for absent sentinels). F is itself obtained by adjoining one comparison, so Shepp applies to the common upper pivot b and separately to the common lower pivot a₁. Bonferroni then gives the safe bound

    t p max(0,(1−u₁)(1−u₂)+(1−l₁)(1−l₂)−1) ≤ 1−p.

For unconditional failure bounds replace each conditional failure by the smaller of 1 and its unconditional failure divided by p. If all comparisons on one side are forced by the poset and the other two fail with unconditional probabilities less than 1/3, p>2/3 forces t=1 even at an interior cut: both nontrivial conditional success probabilities are above 1/2, and t≥2 contradicts the transport bound. The argument does not multiply the two *groups*.

## Two load-bearing tests

1. **Two slots really can occur in the interior.** In the 16-vertex fixture the majority order is transitive and contains the consecutive segment 4,5,6. The two A vertices are 4,5 and b=6, incomparable with both. The probabilities of the five desired directions, in order (F, two upper, two lower), have exact numerators (24705,26250,25535,25218,24489) over 36675. All five are strictly above 2/3. The poset does have balanced pairs elsewhere, so this refutes only the inference from these five local margins to t=1.
2. **The two conditional Shepp groups cannot be multiplied.** In an 18-vertex fixture the majority order is again transitive, and the analogous five numerators are (8897,13015,9751,10204,8922) over 13015, all strictly above 2/3. Within the 8897 extensions in F, the U, L and U∩L counts are 5633, 4158 and 2574. Then 8897 × 2574 = 22,900,878 < 23,422,014 = 5633 × 4158. Thus even in the strict-margin regime the groups can be negatively correlated. This does not refute a different four-event estimate or settle whether t≥3 is possible.

## Reproduction and scope

- The literal Node replay lists 49,690 extensions of the two fixtures, verifies the local margins and the complete majority orientations, and checks the images of all 10,134 actual slides.
- Lean verifies the exact extension counts by chain-prefix DP for the tested comparisons and the strict product failure; the interpretation of the DP, universal transport, and use of Shepp are written arguments, not an end-to-end Lean proof.
- [Shepp's original inequality](https://doi.org/10.1214/aop/1176993791); compare the current [general balance bound](https://arxiv.org/abs/2609.30888). A supported public search index was checked; no priority or actual Google coverage is claimed.
