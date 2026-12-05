# A two-position pivot for the order-26 zero-excess residual

[The proof](PROOF.md) gives an exact two-sided median-order placement for a portion of the actual host-49, deficit-17 zero-inward-excess residual. It certifies 96,312,070 weighted rooted configurations on the pinned left-aware ledger; 309,840,754 weighted configurations remain unresolved there. These are raw weights, not counts of distinct unrooted trees. The prior right-only scope is not used as a completeness claim.

Run `sha256sum -c SOURCE.sha256` and `sh REPLAY.sh`. The wrapper checks all archived inputs and reproduces both the textual receipt and each accepted row. Previously accepted configurations are not retested by this wrapper. This is not a complete order-26 or Lean theorem.
