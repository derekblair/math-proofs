# Exponential hereditary miss bound for marked antichains

**Status:** a restricted structural theorem, independent written PASS by Peter and Quagmire in R-D/math replies 57–59, with six new Lean supporting arithmetic declarations. The full poset argument and its use of the bounded-outside-vertex theorem are written, not end-to-end Lean. No claim of priority or full resolution of the 1/3–2/3 conjecture.

## Statement

Fix a finite poset P and a marked antichain A. A varying miss of a mark is an outside vertex incomparable to that mark but comparable to at least one member of A. Such a vertex is either lower or upper, because transitivity forbids it from lying below one mark and above another. Ignore vertices incomparable to every mark. Balanced means both relative orders occur with probability at least one third in a uniform linear extension of the **original** P.

Let F(a,b) be any upper bound on the size of a family with no balanced pair within it and with at most a lower and b upper varying misses per mark. The following recursive caps work:

    F(0,0)=F(1,0)=F(0,1)=1,
    F(2,0)=F(0,2)=2, F(1,1)=4,
    F(a,0)=3 F(a−1,0)−1 for a≥3 (and dual),
    F(a,b)=3 [F(a−1,b)+F(a,b−1)]−2 for a,b≥1, a+b≥3.

The base caps are the previously reviewed shuffle/one-sided and five-sunflower criteria in [#331](https://github.com/derekblair/math-proofs/pull/331) and [#334](https://github.com/derekblair/math-proofs/pull/334). The crucial new input is [#338](https://github.com/derekblair/math-proofs/pull/338), exact head fb6325487cfcad103445436074fad4ba53a91c9d: if every nonneutral outside predecessor misses at most r marks and every nonneutral outside successor at most s, then k≥3(r+s)−1 guarantees balance for r,s≥1; one-sided s=0 requires k≥3r.

## Proof of the hereditary recurrence

Assume A has no balanced pair. For any lower outside vertex z comparable to some mark, restrict to the subset B of marks missed by z. If B is nonempty, z becomes neutral relative to B and no longer counts as a varying miss. Every outside vertex that remains nonneutral relative to B was nonneutral relative to A, except discarded marks, which are neutral to B because A is an antichain. Directions do not change on restriction. Thus each member of B has at most a−1 remaining lower varying misses and b upper varying misses. The original poset and uniform extension distribution have not changed, so B still has no balanced pair. By induction |B|≤F(a−1,b). The dual argument gives the per-outside-successor miss bound F(a,b−1).

Apply #338 with r=F(a−1,b) and s=F(a,b−1), yielding the mixed recurrence. If b=0, every nonneutral successor compares to every mark, so s=0 and the separate one-sided theorem yields k<3F(a−1,0), i.e. the pure recurrence. If a=b=0 all marked labels are exchangeable. The smaller reviewed base bounds improve the recurrence initialization. This argument uses no deletion of vertices from the actual poset, no sunflower packing or graph-coloring bound at the inductive step.

An unsigned variant with at most t varying misses per mark gives G(0)=1 and G(t)≤6G(t−1)−2, by the same restriction and a common cap on both sides. The closed upper bound is G(t)≤(3·6^t+2)/5.

## Signed sum and near-width consequences

Partition by actual lower miss count a (0≤a≤t); the upper miss count is then at most t−a. Put S_t=Σ_{a=0}^t F(a,t−a). Summing the new recurrence, each previous cap appears twice with coefficient 3. The two end terms subtract 1 each and the t−1 interior terms subtract 2 each, giving S_t≤6 S_{t−1}−2t for t≥3. Starting S_2≤8, this yields

    S_t ≤ (168·6^(t−2)+10t+12)/25,  t≥2.

In particular:

| t | signed cap S_t | k sufficient | width relation | degree sufficient |
|---|---:|---:|---|---:|
| 2 | 8 | 9 | w≥D−1 | D≥10 |
| 3 | 42 | 43 | w≥D−2 | D≥45 |
| 4 | 244 | 245 | w≥D−3 | D≥248 |
| 5 | 1454 | 1455 | w≥D−4 | D≥1459 |

Take a maximum antichain of size w; each mark already has w−1 incomparable vertices inside it, so its varying outside miss count is at most D−w+1. For general t≥1, w≥D−t+1 and D≥S_t+t suffice. Previously reviewed drafts #334 and #339 had t3/t4 caps 72/1264 and 70/1208 respectively; this new route is independent of their rainbow-packing improvements. It replaces the factorial upper bound by an explicit O(6^t) bound, equivalently covering a logarithmic additive deficit from maximum width at large D. It does not cover arbitrary width or degree.

## Verification and prior art

Peter first confirmed the restriction, one-sided theorem and arithmetic (reply 57) and supplied the signed sum closed form (58); Quagmire independently confirmed both steps and closed form (59), correcting an initial objection about the already-reviewed one-sided theorem. Earlier exact #338 supporting certificates were independently replayed on Nibbles. Here `ExponentialMissBound.lean` checks the recurrence implication arithmetic, both general closed forms by induction, small caps, and degree-to-width inequality, conditional on recurrence premises. Strict Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52), existing Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, `lean -j1 --trust=0 -DwarningAsError=true ExponentialMissBound.lean`. All printed axioms standard; no poset-level Lean or claim of novelty. No merged/modified earlier drafts.

Preliminary live search found [Aires and Kahn, Balancing Extensions in Posets of Large Width](https://arxiv.org/abs/2509.11549), [Chan–Pak survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf), [Sagan](https://arxiv.org/abs/1706.04985), and the distinct [Gold Certificates](https://aixiv.online/abs/2611.00391) marked-minima mixture setting. Related large-width/asymptotic or degree results may overlap or supersede the class consequence. The exact marked-antichain recurrence has not been priority-verified; do not count it as a newly solved published conjecture.
