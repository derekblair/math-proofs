# The full three-antichain-anchor case

**Computer-assisted theorem, with no size cap.** Let a finite poset have three pairwise incomparable anchors whose deletion from the undirected Hasse graph leaves components of order at most three. Then some pair is balanced between 1/3 and 2/3 for a uniformly random linear extension.

This closes the last anchor order in the three-anchor, size-three residual split. Together with the chain, single-relation, fork, and dual-fork cases in this PR, the conclusion now holds for **every finite nonchain poset** whose Hasse graph has three vertices whose deletion leaves components of order at most three. The other integrity-six splits and the unrestricted conjecture are not claimed.

## Counterexample order at most 33

Assume there is no balanced pair and label the antichain anchors in their strict two-thirds majority order. The local-type and signature reductions are those in the [low window](../integrity-six-three-antichain-low/) and [middle window](../integrity-six-three-antichain-high/). No repeated type is possible in a counterexample, by the corresponding vertex exchange. A potential counterexample is therefore a clique of distinct component types in the exact compatibility graph, with nonempty arc-consistent signature domains.

Assign a type weight equal to its component order. The weighted maximum search has these two sound cuts. Deleting an unsupported domain option cannot remove the actual restriction of a consistent majority order. Partitioning the prospective types into independent classes permits at most one choice per class, so the sum of the class maxima upper-bounds the possible further order. It is harmless to maximize over types with arc consistency only: the class of such candidates contains every fully consistent signature choice. The exact terminal result has maximum total poset order 33, 7,084,928 calls, and cap flag zero. Thus order greater than 33 is impossible for a counterexample with these anchors.

## The exact top orders

The [order-30 completion](../integrity-six-three-antichain-high/) covers everything below the final three sizes. To cover 31–33, the independent floor enumerator sets its minimum total order to 31 and builds the entire selected-family ledger. There are 10,078 rows, with cap flag zero. The literal very-good-pair filter is applied to the actual merged poset, not a relaxed probability assumption.

| Poset order | Literal very-good pair | Exact GMP chamber count |
|---:|---:|---:|
| 31 | 4,927 | 3,721 |
| 32 | 702 | 660 |
| 33 | 20 | 48 |

Every residual is checked using arbitrary-precision integer counts. The six exact combinatorial chamber polynomials give 4,429 accepted residual rows: 458 contradict the hypothesized orientation and 3,971 have an actual balanced anchor pair. There are no local or cross-component probes and no unresolved row. An earlier independent arbitrary-integer Python spot check agreed with the GMP accepted classes on 139 fixed sample rows.

## Verification and scope

Run `bash replay-top.sh [scratch-directory]` with a C++17 compiler, GMP, Python, and sha256sum. The input hashes are inherited from the audited lower replay. The terminal cap search, top enumerator, literal filter, and GMP outputs were rerun on the released portable sources and exact input bytes. Both the top ledger and the residual rows matched the archived originals byte for byte. The order-21–30 replay is separate and takes substantially more CPU. Its guarded continuation and seam audit are documented in the middle-window report.

The result is an exact computer-assisted proof. The graph reduction and full census are not verified end to end in Lean; supporting arithmetic in this PR does not certify the entire theorem. No claim of priority or of a general 1/3–2/3 solution is made.
