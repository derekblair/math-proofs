# Fixed-site queue replacement

This Std-only module extends `MedianQueue.lean` without altering it. It is queue arithmetic, not an embedding theorem. The graph proof still has to supply the actual same site, preserved depth offset, and certified unrooted seat bounds.

- `fits_replace_le_tail`: arbitrary fixed lists before and after the site, old width W, any consumed mass p, and integer deadlines. If the new size is the old size plus a natural delta and the new tail is no larger, W + 2*delta works. No reorder or change to other jobs is involved.
- `fits_replace_same_tail_iff`: exact fixed-width criterion when the tail is equal. Test the unchanged prefix at W, and the old site plus its continuation at W - 2*delta, starting after the unchanged prefix mass. This also explains when the upper bound need not be attained (the prefix might dominate).
- `fits_replace_grow`: simultaneously increase size and seats by delta at unchanged depth.
- `fits_replace_singleton_by_tight`: replace a singleton at depth d by a branch of size b≥1 with certified seat bound b at exactly d; cost at most 2(b−1).
- `peak_replace_le_tail` and `grow_peak_sharp`: the global bound and a family attaining equality for every natural delta at every natural offset, with consumed mass 0 and a one-job queue.

New source SHA-256: d756ea40e245dcddfde5218c6a4e2c2ee2b52122bf10288cc68046eb6481c77c.
Base SHA-256: 131aa65598c98fe3efe4248d003926ad655405c7502cf1a3d209b730a1207655.

Read-only Lean 4.34.1 replay: concatenate the exact base and new source with its first line omitted (it imports the base); pipe into `lean -j1 --stdin`. The checked receipt is `REPLACEMENT.log`. For modular replay in a writable workspace use `lean -o MedianQueue.olean MedianQueue.lean` and `LEAN_PATH=. lean -j1 MedianQueueReplacement.lean`. The observed run was stdin, not modular. All audited declarations use only standard Lean axioms; no native decision or sorry is used in the replacement module.
