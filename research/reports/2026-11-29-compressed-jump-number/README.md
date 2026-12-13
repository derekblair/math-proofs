# Compressed jump-number algorithms for chain substitutions

Input: a finite quotient poset together with positive binary-encoded chain lengths. Each quotient vertex is replaced by a chain, with all cross-chain comparabilities specified by the quotient. The expanded poset can be exponentially larger than the input.

- [Maximum and succinct witnesses](jump-compressed-greedlex.md): batch the published GreedLex rule to compute the exact maximum and a compact maximizing extension; the companion interpolation replay produces compact exact-target extensions above a given lower witness.
- [Endpoint formulas](jump-compressed-endpoints.md), [interval endpoints](jump-compressed-interval-endpoint.md), and [fixed-dimensional maxima](jump-compressed-maximum-fixed-dimension.md) give alternate proofs and algorithms.
- [Minimum at bounded Hasse treewidth](jump-hasse-treewidth-minimum.md) gives a separate exact algorithm on a supplied bounded-width decomposition. This is not a polynomial-time algorithm for unrestricted quotient minimum.
- [Counting feasible bump sets](jump-hasse-treewidth-counting.md) gives an exact signed dynamic program and separates this count from the hardness of counting full optimum extensions, even at height two.

Run the JavaScript files with Node.js; the Lean companions check supporting identities, not the entire algorithm. The report discusses the relevant GreedLex and graph-theoretic prior work; no priority claim.
- [Counting full optimum orders and histograms](jump-count-optimal-orders-treewidth.md): exact XP in cover treewidth, FPT in cover treewidth plus optimal run count, and FPT in incomparability treewidth. This is distinct from counting only the optimal bump sets.
- [Exact low-jump counts for binary chain substitutions](jump-compressed-low-count-treewidth.md): count the optimal orders or a low-jump prefix without expanding binary-length chains, in fixed-parameter time in width and the number of requested runs.

- [Hierarchical low-jump counts](jump-compressed-hierarchical.md): Exact low-jump coefficients on lexicographic substitution DAGs with binary-chain leaves and supplied bounded-cover-width quotient decompositions. Two endpoint flags, fast subset convolution, and exact unexpanded depth-120 replay.

- [Exact fixed-jump order indexing and uniform sampling](jump-compressed-fixed-profile.md): direct required-jump profiles on compressed substitution DAGs, exact conditional counts, and compact deterministic unranking. Includes literal profile, fast-join and exact rank round-trip replays and supporting Lean.

- [Exact jump minimum and compact optimum witness](jump-compressed-modular-minimum.md): output-score-independent evaluation on DAGs with supplied bounded-width quotient covers, building on the classical two-representative lexicographic substitution rule.

- [Fast unranking after preprocessing](jump-compressed-positive-unrank.md): Positive fixed-jump profile tables support exact per-output unranking in 2^{O(K+t)} times a polynomial in the compressed input and log N; exact inverse-transition and binary-cut replays.

- [Counting all linear extensions of compressed DAGs](compressed-extension-count.md): fixed-modulus counts without expanding binary chain lengths, and exact counting polynomial in output bits at fixed incomparability-component size. This counts all orders, not a specified jump score.

- [Exact jump-count separator rank lower bound](jump-separator-rank.md): slack-chain interpolation gives rank at least ⌊(k+t−1)/(2t)⌋^t at exact score 2k across a specified t-label separator. This rules out that smaller uniform bilinear state representation, not unrelated algorithms or changes in decomposition.

- [Counting extensions with a chain backbone or bounded component modulator](poset-spine-modulator-count.md): exact sparse integer transfer for a binary-length chain with a few exceptional types, and a structural compression from bounded quotient incomparability vertex integrity. Exact small and huge replays and a Lean algebra companion are included.

- [Exact most-balanced comparison without expanding a binary chain](poset-chain-balance.md): when the exceptions are individually labeled, uses ranked subset convolution and a monotone rank search to return the exact best pair in `2^k` times a polynomial in the compressed input size. Exact replays and supporting Lean only; no general balance-existence claim.

- [An exact all-marginal index](poset-chain-balance-index.md): preprocess once, then query any exception against a binary chain rank in `O(k²)` arithmetic operations. Exception-pair queries are lookups. The potentially exponential computation does not recur during the search for a most balanced pair.

- [Long-gap balance theorem](poset-chain-wide-gap-sharper.md): a median-gap atom bound gives strict balanced comparisons after uniformly stretching every gap by `1 + ceil(cuberoot(2) k)` when `k ≥ 2` (four gaps for `k=1`). Applies to the stretched poset, not to arbitrary unstretched input. Supporting Lean and exact replays are included.

- [Exact minimum stretch factor](poset-chain-optimal-stretch.md): `floor(k/2)+2` for `k ≥ 8`; the minima for `k=1,…,7` are `2,4,4,4,5,6,6`. This improves the earlier sufficient bound and gives matching lower examples. Written proof, two exact replays and Lean supporting algebra; not an unrestricted balance theorem.
