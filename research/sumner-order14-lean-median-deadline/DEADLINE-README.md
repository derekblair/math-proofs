# Median-order deadlines to typed tournament embeddings

Pinned Lean 4.27 and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900. Run the script from a Mathlib environment with `lake env sh /path/to/replay-deadline.sh`.

`embedFromMedianDeadlines` formalizes the directed-spine attachment step with actual eligible Finsets. Its single host order is maximum-forward over permutations and free of repeats; each spine point is given a decomposition into earlier spine vertices, that point, and later spine vertices. Numeric deadlines visit inward and outward branches separately. Each reserve starts at zero because the host order already has disjoint spine, left, and right blocks. Each successful placement uses exactly its component size while its local unavoidability bound may be larger. Pattern arcs include the embedded spine, all internal branch arcs and the specified attachment arc for each branch. `exactHostSplit` produces actual blocks from the total host cardinality.

The layer assumes the spine embedding and certified local branch maps, and does not prove the tree decomposition, complete roster cover, or Sumner at order 14.
