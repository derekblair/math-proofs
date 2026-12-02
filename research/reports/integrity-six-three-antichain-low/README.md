# Three incomparable anchors: 1/3–2/3 through order twenty

**Computer-assisted theorem.** Every poset on at most 20 elements with
three incomparable anchors whose removal from the undirected Hasse graph
leaves components of order at most three has a balanced pair. Orders
at most 14 follow from [Gupta's exact census](https://arxiv.org/abs/2607.23926);
the independent computation here verifies the remaining orders 15–20.

Under the contrary assumption, orient every pair by its probability
strictly exceeding 2/3. This gives a total order: the conjunction of
two such events has probability strictly greater than 1/3, ruling out
a directed triangle. Label the three antichain anchors in this order.
This is a relabeling of the given poset, not a symmetry assumption.
Reuse the [normalized local-type gluing and duplicate-type
reduction](../integrity-six-three-weak-anchors/). Local component orders
are joined on their three shared anchors; every intercomponent comparison
factors through the anchors. Identical local types have exchangeable
corresponding vertices, so repeated types are not counterexamples.

For each of 558 types, the single/pair projected majority filters retain
every possible restriction of a hypothetical majority order under the
actual exterior mixture. For any selected subtree pair, the contribution
of the exterior gap tuple g to the local gap tuple r is the number of
independent shuffles, the product of the binomials (g_i+r_i choose r_i).
At order cap 20 the coordinate-elevation identity from the linked
report reduces all smaller exterior sizes to the largest size allowed.
A hypothetical counterexample therefore retains only edges passing
the exact smoothed-cone test for that cap. The initial pair universe
has 111,660 rows: 19,539 have no compatible projected signature. Of the
92,121 nonempty rows, the smoothed test cuts 32,870, retaining 59,251.

DFS uses ascending type IDs and prospectively filters candidates by
each selected signature domain's support. Arc consistency never deletes a
signature of a true joint assignment. Any candidate that could complete
such an assignment must have a supporting option in each already chosen
domain; thus the forward-support intersection is also safe. A subtree
can be pruned by [Zaguia's very-good-pair criterion](https://arxiv.org/abs/1610.00809)
if every admissible later component adds the same strict lower neighbors
(relative to its own internal vertices) to both witnesses and also
adds the same strict upper neighbors. Previously existing comparabilities
are unchanged: any path through a later component between two anchors
can be shortened to their already-known induced relation. Hence the
equality on one side and both chain differences on the other are preserved.
This condition is sufficient, not used as a necessary property.

The remaining selected families use the exact six anchor chambers and
the per-component factorial polynomial product from the preceding
reports. A node is accepted because it has an actual balanced pair or
because its exact anchor count contradicts the hypothesized strict
majority order used for normalization.

## Completed low window, four checked contiguous ranges

| Absolute DFS interval | Hereditary cuts | Standalone very good | Exact accepted | Wrong preferred order (subset of exact) |
|---|---:|---:|---:|---:|
| [1, 32,000,000] | 20,353,509 | 1,446,021 | 5,989,289 | 940,304 |
| (32,000,000, 69,000,000] | 22,630,512 | 1,658,375 | 8,290,636 | 1,507,388 |
| (69,000,000, 110,000,000] | 21,467,197 | 1,935,826 | 13,203,157 | 2,390,902 |
| (110,000,000, 138,085,416] | 13,517,430 | 1,078,424 | 9,924,521 | 2,438,587 |
| Total | 77,968,648 | 6,118,646 | 37,407,603 | 7,277,181 |

There were 487,971 exact local probes and zero misses. Subtree cuts
are recorded on their root nodes, not on each discarded descendant.
The final run exited normally; its absolute call count is 138,085,416
and cap flag is zero. Its exact counters are for that suffix only.
The other interrupted runs are credited only through their last fully
logged checkpoints. The three exact checkpoint spines were
`3 35 40 46 356 504`, `9 30 42 67 482`, and `28 33 43 361 451 493`.
Resuming reconstructs the same candidate stack and signature domains
down the spine, excludes the recorded checkpoint from new proof counts,
and continues its descendants and larger siblings in the same DFS order.
A separate smoke run found the same next four DFS paths and proof
counters using uninterrupted traversal, ordinary ordinal skip, or a
checkpoint-path jump.

Run `bash replay.sh` with Python 3, GNU-like C++17 and sha256sum.
It regenerates all three hashed data files and can run the entire
census uninterrupted, without relying on the checkpoint machinery.
The portable source compiles and input generation was checked; the
credited exhaustive result is the contiguous ledger above. Lean proofs
of coordinate elevation and supporting arithmetic are in the preceding
reports. Graph reduction, pruning coverage and enumerations are not
formalized end to end. This report does not settle orders 21–30 for
this anchor shape, other remaining integrity-six branches or the
unrestricted 1/3–2/3 conjecture.
