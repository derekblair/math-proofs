# Relative spatial mixing for arbitrary local events in thin posets

2026-12-03. The [earlier regeneration result](THIN-POSET-LOCAL-BALANCE.md) controlled additive errors for individual comparisons. The improvement here is a uniform **relative** bound for the entire law of the order induced on a central interval, including events whose probability is exponentially small in the interval size. It rests on an all-state, not just canonical-state, regeneration bound. This is not a finite certificate at exactly 1/3.

Let P be a finite poset with at most D≥1 incomparable elements per element, numbered in any one of its linear extensions. Use zero-based element labels and cut times equal to prefix length. Put
```
B = binomial(2D,D), C = binomial(4D,2D), q = 1−1/B.
```
For a central interval I=[i,j) and buffer L≥3D, let Q be the induced poset on [max(0,i−L),min(n,j+L)). Let m=floor((L−D)/D) and δ=C q^m. For δ<1, uniformly over every event E determined by the induced total order on I,
```
(1−δ)^2 Pr_Q(E) ≤ Pr_P(E) ≤ (1+δ)^2 Pr_Q(E).
```
A side with padding clipped to the true boundary costs no factor; use the one-sided factor if only one cut is imposed. An event with zero local probability has zero global probability as well, including when δ≥1. Compared to simple total variation, this preserves all event odds to relative error O(δ), regardless of how rare they are.

## All-state cut probability floor

At cut k, write I_k for an arbitrary reachable k-element ideal, not necessarily the canonical one. Condition on any legal prefix at time t≤k−2D. Every extension has displacement at most D relative to the canonical order. In a witnessing extension for I_k, this says that I_k contains the first max(0,k−D) canonical elements and is contained in the first min(n,k+D). Therefore in every extension all elements present through cut max(0,k−2D) are in I_k, and all elements of I_k are present by min(n,k+2D).

In the window of positions between those cuts stably partition the I_k elements ahead of the others. This preserves all relations because I_k is an ideal: any exchanged pair moved an ideal element left of a non-ideal element that cannot be required to precede it. Internal orders are unchanged, and the fixed prefix is unchanged. Each image has at most binomial(4D,2D) preimages, since the inverse ambiguity is a shuffle of the two induced lists with sizes at most 2D each. Consequently the conditional probability of every reachable ideal I_k is at least 1/C. This is also true for arbitrary mixtures of legal histories before the buffer.

## Upgrade coupling to relative error

For the left truncation, compare uniform P with uniform P conditioned on the canonical ideal at cut s=i−L, only when s>0. Couple the two history laws forward by their common canonical atom every D steps using the previous regeneration result. At cut k=s+mD, their state laws μ,ν differ in TV by at most q^m. The all-state bound applies to ν because mD≥2D. Every element of I occurs at position at least i−D≥k (zero based). Conditional on the ideal at k, the order of I is governed by the same uniform extension of the remaining poset in both experiments.

Let h(J) be the conditional probability of E given ideal J at k. Since h≥0, |μh−νh|≤q^m max h. Since ν(J)≥1/C for every legal J, νh≥max h/C. Thus |μh−νh|≤δ νh. This is the key point: the event probability itself controls the error bound, rather than being compared with a fixed additive TV error. If νh=0 then both are zero, for any δ. The same proof gives the right truncation by applying it in the dual after the left cut has been imposed. A canonical cut is obtained by adding forward comparisons across it, which do not increase D and leave within-block orders unchanged. Imposing both cuts makes Q an ordinal block, so its internal order is uniform; multiplying the two bounds proves the claim.

For example, a conjunction of many local orientation constraints can have very small probability while all its probabilities and their ratios remain controlled by the same padding as for one comparison. The result also gives uniqueness of any limiting central-order law under ever more distant finite exteriors with identical central data, because the relative factors converge uniformly. It does not distinguish equality at 1/3 from exponentially small exact violations. The [symmetric-transfer barrier](SYMMETRIC-TRANSFER-EXACT-SIGN-BARRIER.md) explains why a generic contraction argument alone is insufficient for that step; it does not assert that those matrices are poset-realizable.

Run `node check-thin-poset-relative-mixing.js`. The exact banded-ideal replay checks 927 history/target-state pairs and one- and two-sided bounds for 108 multi-comparison events, all of probability at most 2^−12, in posets up to 364 elements. Of those, 70 have nonvacuous stated lower bounds and 8 have genuinely different global and truncated event probabilities. General proof written, not Lean formalized.
