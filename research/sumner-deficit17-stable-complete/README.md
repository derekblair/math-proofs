# Complete stable deficit-17 family at n≥33

**Theorem.** For every n≥33, every oriented tree on n vertices with a leaf
whose parent has at least n−17 incident arcs opposite to that leaf edge
embeds in every tournament on 2n−3 vertices.

The prior [stable lower bound](../sumner-deficit17-stable-lower-bound/README.md)
and [exact zero-excess cohort](../sumner-deficit17-stable-zero-excess/README.md)
leave at most 1,519,614 signed words. The entire remaining positive
low-excess cohort now has exact certificates on 63-vertex hosts and a
stable extension to every larger order. The complete lower bound is
therefore the exact stable total of 29,261,249,800 qualifying reversal
classes at each n≥33.

[Host-63 proof and audit](host63-audit.md): 64 shards, 3,300,443 exact
pattern/tree comparisons, zero unresolved words. Recompute the
bounded corpus and certificates with Node.js 24 and
`node host63-replay.js outward-lit-stream.js host63-solver.js`.
Check the bundled receipts with
`python3 independent-receipt.py host63-replay.log`. The exact build uses
two bounded workers and can take substantial time.

This is a restricted computer-assisted theorem, not an exact result
for the deficit-17 family at n≤32, unrestricted Sumner, end-to-end
Lean verification, or a claim of priority.

The sole width-six witness also has a standalone replay,
`node host63-width6-lift-control.js`, preserving the same exact
injections at host orders 63, 65, 67 and 79.
