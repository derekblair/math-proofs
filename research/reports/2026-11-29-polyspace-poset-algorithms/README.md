# Polynomial-space exact algorithms for general posets

On an arbitrary n-element poset, the [antichain-volume method](linear-extensions-volume.md) gives O*(2.478^n) plain counting, ranking and unranking in polynomial space. The earlier general counter and the jump algorithms use O*(2.4889^n) bit time and polynomial space:

- [Count labeled linear extensions](linear-extensions-polyspace.md).
- [Count extensions of every jump score, and find the exact minimum jump number](jump-hist-polyspace.md).

Run the three Python files to reproduce the exact fixture comparisons. The Lean companion checks the exponential constants, recursive matching fixed point, and counting identities, not the entire algorithms. See each report for the same-space primary baselines and explicit limits. No priority or practical runtime claim.

- [Unranking at any attainable jump score](jump-hist-polyspace-unrank.md): construct a witness for any exact score or sample uniformly within that score via a uniform rank, with the same asymptotic time and space for unranking.

- [Required/forbidden adjacency and tally histograms](poset-jump-adjacency-streaming.md): stream `3^s` orientations to recover exact original jump scores with marked-pair conditions, still polynomial space for every number of marks. Integrated replay and Lean factor/closure identities.
