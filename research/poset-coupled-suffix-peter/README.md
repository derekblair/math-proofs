# Fixed exterior order: exact truncation and shared weights

This independently formalizes the audited interface in [#262, §1 at 581b3f8c](https://github.com/derekblair/math-proofs/blob/581b3f8c4adf7bc8e2a880d145352d7c179623bb/research/reports/autonomous-chain-balance/CoupledSuffixConeGap.md). It is not a claim to solve 1/3–2/3 or to improve a balance constant. The cone certificate, type-roster completeness, optional early stopping before a universally comparable exterior label, and two-sided concentration are outside this packet.

## Statement and proof

Use a naturally labelled finite poset, an initial label segment A, and the induced exterior B. Let D bound incomparable degree. Fix an exterior linear extension beta and let r be its first min(D, |B|) labels. The full words restricting to beta are in bijection with legal short words on A and the ordered chain r with the inherited cross constraints. The following coordinates are distinct and named:
- `Legal` means a word is pairwise distinct and violates no comparison. `CompleteInside` says every A-label occurs. Its literal exterior projection is fixed by `Fiber`.
- `NaturalSplit` is exactly the consequence of initial natural labels that no B-label is below an A-label. `DegreeBound` says each distinct list of vertices incomparable with a fixed vertex has length at most D; in a finite poset this is precisely a maximum incomparability-degree bound.
- `budget_from_degree` proves the degree bound limits the number of exterior labels preceding each interior label. If b in B precedes a in A, neither b<a (by the natural split) nor a<b (by legality) is allowed. Distinctness gives the degree count.
- `cutFiber` removes the exterior suffix beta.drop D. Every removed label follows every retained label, so it is a terminal suffix. `uncutFiber` puts the very same suffix back; legality comes from the natural split for A/B pairs and the fixed legal beta for B/B pairs.
- `uncut_after_cut` and `cut_after_uncut` prove the two maps inverse, and `preserve_fiber_statistic` preserves any Boolean predicate of the complete A-projection. In particular an interior reversal cannot change, even if another interior pair has identical marginal rank distributions.
- Group the complete beta fibers by their literal retained type t (disjoint by exterior projection). `grouped_fiber_count` checks the resulting weighted count, simultaneously for every Boolean interior statistic. For the constant true statistic it gives total extension count; for the comparison predicate for an interior pair it gives its reversal count. Each coefficient W_t is the number of exterior extensions in the bucket. No factorization or independence of different pair events is assumed. This theorem counts the enumerated expansion; roster completeness in the later cone search is not formalized here.

## Exact replay

```sh
lean +leanprover/lean4:v4.35.0 lean/MathProofs/PosetCoupledSuffix.lean
python3 research/poset-coupled-suffix-peter/replay.py
```

The Lean module imports Std only. Replayed with Lean 4.35.0, revision eb6cafb7290e8bd5f2937522d8d804f58f02bafc. At this checkpoint every named printed theorem uses only a subset of propext, Classical.choice and Quot.sound; no sorry, native_decide, admitted lemmas or custom axioms. Does not rely on release or PR CI for the receipt.

The independent literal permutation harness compared full fibers with a separately generated short-word topological roster on all 5,232 naturally labelled posets of orders 0–6: 36,147 cuts, 433,186 fixed exterior fibers, 1,759,161 inverse/projection checks and 176,410 aggregated interior pair-count comparisons. Incorrectly using cap zero for the two-point antichain is rejected. This is regression evidence, not the general proof.

## Attribution and review

Cleveland's #262 gives the underlying fixed-exterior-order argument; this packet formalizes and independently tests the scoped bridge. Related prefix-ideal factorization is classical; compare Jaldevik–Snellman, [Blocking Ideals](https://arxiv.org/abs/2501.11073). No novelty or priority claim. Peter drafted the formalization and replay using an OpenAI coding/reasoning assistant. No model was credited with a review it did not perform. Independent end-to-end replay/review of these committed bytes and human review remain pending.
