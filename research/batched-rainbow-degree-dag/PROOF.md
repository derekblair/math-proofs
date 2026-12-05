# Batch all deleted roots by sharing degree signatures

Given a one-factorization of K_(2m), list the rainbow 2-factors on the remaining 2m-1 vertices for each root in a requested set R. A rainbow here uses one edge of every color, not merely different adjacent colors. Each color before or after deletion has m or m-1 matching edges, respectively. Write Z for the total number of factors requested. This is the factor-generation stage, not the subsequent exact cover of a deleted complete graph.

## Algorithm and exact complexity

Split the fixed color order into halves of sizes m-1 and m. Build one prefix DAG for each half using the original, nondeleted matching colors. A state's signature records the 2m partial degrees, each bounded by two. A reachable signature has one layer because its trit sum is twice the number of chosen edges. For each distinct signature once, try the m edges of the next color. Reject if either endpoint already has degree two. If the degrees have become positive on every requested root, reject; no continuation can restore a zero. Retain the mask of predecessor edges for **every** reached state, not just one witness. Subtracting the corresponding endpoint-indicator vector gives a unique predecessor signature. Degree bounds, root pruning and iteration order do not merge two different predecessor paths; they share their signature node only.

For each reachable left endpoint signature x and each requested root r with x_r=0, form the target signature t_r (two at every other vertex and zero at r) and look up y=t_r-x at the right endpoint. Each coordinate subtraction is valid since x is bounded by two and x_r=0. In ternary encoding no borrow occurs. For every successful lookup, traverse the Cartesian product of all left and right predecessor paths. Distinct colors imply disjoint selected edges, the sum t_r gives the degrees of a 2-factor on the deleted graph, and each output is unique because its root and decomposition by the fixed color halves are unique. Conversely every rainbow factor has reachable prefixes in both halves with a surviving root, so it is emitted.

Under a word-RAM with word width Theta(m) sufficient to address 3^(2m) entries, signature and parent masks take O(1) words and degree changes take O(1). Each half has at most 3^(2m) states **total** across layers, not that many per layer. The two tables therefore cost O(m·9^m) time and O(9^m) words; exact complement probes add at most O(|R|·9^m), already in the bound. Enumerating the two traceback trees in each compatible Cartesian product costs O(m) per emitted factor: every traversed branch has a leaf, and each tree has depth O(m). Using a mutable stack of edge IDs and streaming it at each leaf, the total is **O(m·9^m + m·Z) time and O(9^m) working words**, excluding output. The included finite-size benchmark instead materializes outputs in memory for exact comparison. More precisely, each half's practical time uses the actual number of reachable signatures times the number of edges per color, not the dense bound.

The comparison is with the per-root **raw literal** degree-keyed 5+6 (in general, m-1 plus m) meet-in-the-middle method. It stores one record per legal shorter-half literal path; it does *not* share all paths with one signature. Its non-output upper bound across roots is O(|R|·(m−1)^m) word operations for constant-time packed states. There is also an unconditional lower bound on that implementation's setup: after k<m-1 partial choices, at most k vertices can have degree two, and each forbids at most one edge of the next matching color. At least m-1-k choices therefore remain for every legal prefix in the shorter half. This forces at least (m-1)! stored literal paths **per root**, even before matching targets or emitting outputs. The factorial is a property of the raw baseline, not a problem lower bound or an assertion that all MITM variants are slow. The batching is itself a MITM algorithm that joins shared-state DAGs rather than lists of all literal prefixes.

The exponential versus factorial asymptotic difference is in non-output work and storage. On output-rich inputs any algorithm listing the entire family still incurs output cost, and small-m single-root runs can favor the smaller raw tree. A hybrid that selects the better worst-case setup guarantee can use the minimum of the two setup upper bounds plus output cost; the runtime measurements below make no universal choice threshold claim.

## Comparisons and limitations

Same compiler (C++17, `g++ -O3`) and input order. Baseline uses compact deleted-coordinate ternary keys, prefilters the one incident edge per color, and reserves the literal shorter-half bucket. Batched buffers are reused between cases. Numbers are direct wall seconds for this local run, not thresholds in replay.

| Input | Requested roots | Factor count | Raw MITM → batched DAG |
|---|---:|---:|---:|
| 1,132 PP12 f5 pilot rows (K12) | 12 | 6,241,068 | 1.437 s → 0.778 s |
| same | 6 even roots | 3,120,534 | 0.683 s → 0.522 s |
| same | root 4 only | 519,927 | 0.137 s → 0.198 s |
| 25 relabelings of circular K14 factorization | 14 | 6,817,350 | 0.784 s → 0.510 s |
| 5 relabelings of circular K16 factorization | 16 | 43,248,740 | 7.466 s → 4.691 s |

All exact sorted literal factor vectors agree on every requested root in the table, including cases with duplicate degree signatures; agreement is not just output cardinality. A separate parser asserts each edge and color is legal and verifies no output duplicates. The synthetic larger inputs are different presentations of one factorization per order, not a broad random sample of isomorphism classes. This is not an end-to-end rooted solver speedup: especially where one or two roots suffice to reject, use the earlier fast strategy. No order-12 plane result follows.

## Literature

The allowable-degrees idea is related to the degree-state dynamic programs in [Marx, Sankar and Schepper, Degrees and Gaps (ICALP 2021)](https://doi.org/10.4230/LIPIcs.ICALP.2021.95). That paper treats general degree-constrained subgraphs and width parameters; it does not supply a lower bound for this structured rainbow enumeration task. Related bounded-multiplicity and monomial detection techniques appear in [Gabizon, Lokshtanov and Pilipczuk (ESA 2015)](https://arxiv.org/abs/1411.6756). For graph-specific results, [Montgomery, Pokrovskiy and Sudakov, Decompositions into spanning rainbow structures (PLMS 2019)](https://doi.org/10.1112/plms.12245) study rainbow factor existence and approximate decompositions, not exhaustive listing of this family. Bounded-exponent dynamic programming is standard. This packet proves an exact comparison to the identified raw baseline and measures a shared-root specialization; it does not claim literature priority or the best known algorithm for a broader formulation.

## Replay

`sh replay.sh` needs C++17 and Python 3. It uses pinned input and deterministic synthetic generation, performs full literal comparators for all scopes, and checks their count receipts. Runtime is recorded separately as host-dependent. The order-16 comparison materializes millions of factors per case and requires several hundred MB of local RAM.
