# Exact primitive-count benchmark for mutable-topology signed triangle prefixes

Run python3 benchmark.py (Python 3, standard library) to regenerate COUNTS.jsonl. The program requires exact complete sequence equality among all three engines on every workload; at sizes ≤13 it independently recomputes every triangle sum after every edit as a fourth oracle. All arithmetic is exact Python integers. No elapsed-time benchmark or fast matrix kernel is claimed.

**Direct** scans the smaller current live row before each nonzero edit and updates state, deleting zeros. This is a plain adjacency-intersection reference, not a best-known dynamic solver. **Memoized** is the same engine with offline knowledge of edited pairs, caching each queried pair's latest unscaled derivative. An update to e invalidates all cached other query pairs sharing an endpoint, even if their closing edge is missing; e's own coefficient is independent of its own weight. Invalidation checks are counted separately. **Edited topology** enumerates two-or-more-mutable support triangles using a degeneracy orientation, accumulates derivative ranges per edited edge, and computes immutable dots once per edited edge. Zero edits are skipped uniformly and emit zero.

The positive family has a connected dense old graph (complement of a path, plus some old path weights). Edits are on the path, with alternating signed repeat cycles on matching edges, and intervening cold path edges edited once. It forces zero old weights, negative edits, exact cancellations and range handling. The hostile family starts empty and inserts all edges of a complete mutable graph once. Both have quadratic edit count in n.

Field additions plus multiplications, including signed state prefix maintenance, fixed dots, range additions and final delta scaling:

| Workload | Vertices | Edits | Direct | Memoized | Edited topology |
|---|---:|---:|---:|---:|---:|
| Positive | 64 | 2,089 | 261,272 | 19,536 | 14,485 |
| Positive | 128 | 8,274 | 2,093,958 | 80,016 | 57,653 |
| Positive | 256 | 32,932 | 16,765,528 | 323,856 | 230,005 |
| Hostile | 64 | 2,016 | 87,360 | 87,360 | 385,056 |

At n=256 topology uses 72.9× fewer counted field operations than direct, but only 1.41× fewer than memoization. Both buffered methods have near-linear input-size growth on the positive family; the gap between them is not an exponent improvement. On the hostile family topology is 4.41× worse than direct in the same metric. The cubic direct count on the positive workload follows from scanning linear-size rows on quadratic edits. The topology theorem gives soft O(M+d(a+q)+J₂); here d=1 and no support triangle has two high-frequency edited edges, so its work is soft-linear. On hostile instances topology pays cubic enumeration. None of these comparisons improves the unrestricted sparse exponent or gives a best-method speed claim.

COUNTS.jsonl also records explicit inner dictionary probes, binary-search comparisons, orientation heap pushes/pops, triangle emissions, long-range branch counts, memo hits and invalidation checks. These are named separately rather than added without a cost model. Initial container construction, Python iteration/indexing, sort internals, unary sign operations, container writes and debugging checks are not represented by aggregate counters. Memo pops are recorded under invalidations, not inner probes. Field operation counts cover weighted additions and multiplications in all three engines, excluding debug/reference checks.

Cold verification: extract, run sha256sum -c SOURCE.sha256, regenerate counts and compare bytes with cmp. No dependencies, remote writes, Lean proof, wall time, or priority claim.
