# Two remaining motifs for all nine-edge fixed pattern counts

The [proof](PROOF.md) reduces every fixed nine-edge ordinary non-induced pattern count, on the same signed sparse graph, to a strict O(m^(1.999+ε)) remainder plus the triangular-prism and K3,3 counts. The complete 73-support census and the two previous weighted menus leave exactly these two blocks. The reduction gives exact coefficients, including 64 for each term in the nine-matching difference. It neither supplies either missing kernel nor claims Lean verification.

Run `sh replay.sh` to recheck the overlap and exact coefficient controls against the committed inputs.
