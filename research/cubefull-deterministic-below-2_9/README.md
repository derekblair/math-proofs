# A strict rational improvement below the 2/9 bit exponent

For binary X, every consecutive pair of cubefull integers with larger endpoint at most X can be listed deterministically in O_epsilon(X^(11111/50000+epsilon)) bit operations, for every fixed epsilon > 0. This is the same exact-listing model and proof machinery as the [pinned 2/9 packet](https://github.com/derekblair/math-proofs/tree/f4297736b8397155f8dbeab1fdc9802095e30f92/research/cubefull-deterministic-2_9), with a slightly smaller exact threshold: 2/9 minus 1/450000.

The underlying localization, high-factor recovery, smooth batch factorization and exact candidate reconstruction are unchanged. The only change to each original tape is the rational cost threshold; the independent exact replay rebuilds every affected inequality at the new threshold and rechecks all positive Farkas margins. A positive uniform relaxed-face thickness remains, so the proof extends from the normalized face to actual dyadic boxes by exactly the earlier reduction. Thus this is a strict asymptotic improvement, not a practical speed benchmark or a separate proof algorithm.

The acceptance output records the twelve complete disjoint cases, 89,516 exact-feasibility queries, 71,957 exact strict prunes, 240 partition nodes, maximum depth 16 and positive minimum face thickness 77/160000. The result neither establishes that any adjacent cubefull pair exists nor makes the proof Lean-verified. No literature priority claim is made.

To reproduce, verify and extract the pinned source archive (SHA-256 be42f218c9fb8869c099d9a155f98750c6930ae6a6870384d878be93c8c193e0) and run `python3 replay.py EXTRACTED/cubefull-2_9 | cmp - EXACT.log`. This command requires no numerical optimizer.
