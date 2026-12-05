# Budgeted pair releases: exact archive witnesses and route weights

In the existing ideal archive model, give the slot path a fixed set of k exceptional allowed pair rows and permit at most b distinct exceptional replies. A sufficient fixed witness family consists exactly of the nonempty supports with at most b+1 contiguous runs whose allowed exceptional pairs connect those runs. If compatible raw histories can expose the exact complement of every such support, every member of that family is necessary.

For fixed b≤k, the worst-case family size is sharply Θ(n^(2b+2)). The endpoint-gap count computes exact witness totals and authenticated route-tail weights without listing the supports, in O(n + poly(k)·3^(2k)) arithmetic operations, with bit costs separate. The replay compares 8,542 family counts and 372 route weights with literal oracles.

Archive SHA-256: `f5fc1e07f5cb14afd837fdcb4560556f069cab8d6f9dc7988678996186c976ff`. Extract and run `sha256sum -c SOURCE.sha256` and `python3 control.py | cmp - REPLAY.log`. Conditional on the earlier trusted setup, authenticated routing, atomic erasure, no rollback, and classical release interface. Not a new KEM, an implementation audit, or a claim of stronger cryptographic primitives.
