# An implemented logarithmic backend for changing path forests

The [general affine top-tree theorem](LINK-CUT-FOREST.md) delegates the
arbitrary-degree dynamic topology to an existing top-tree backend; its
companion truly rebuilds affected components. This smaller backend
implements the logarithmic operations when every connected component
is a path. Links may attach only distinct-component endpoints. Cuts,
isolated epochs, duplicate record edits, and joins requiring reversal
of either path are supported. The audit itself always gives an exact
answer.

Store each path as an alternating sequence of direct epoch tokens and
difference link tokens. A contiguous interval summarizes its rows by
projecting to the first and last epoch variables occurring in its
tokens. A single-epoch interval has just one variable. Adjacent token
intervals share exactly their joining epoch: the cut is either between
an epoch token and the following edge token or between an edge token
and the next epoch token. Consecutive affine composition therefore
joins on one common variable and eliminates at most three \(d\)-vectors,
using the same exact projection routine as the general reference.
A path reversal exchanges the two boundary labels and their coefficient
blocks; the relation's set of physical epoch assignments does not
change.

Maintain each sequence as an [implicit randomized treap](https://faculty.washington.edu/aragon/pubs/rst96.pdf)
with subtree sizes, cluster summaries, and parent pointers. Link
normalizes endpoint order with a lazy reversal if necessary, then
concatenates the two treaps and one new edge token. Cut isolates and
discards its one edge token by rank and two splits. A record edit
recomputes its own token and ancestors. Root counts use the same
old-flag/new-flag accounting as before. The only potentially long
traversals are the standard treap operations and parent walks; no
forest rescan occurs.

Priorities can be sampled uniformly from a range of size at least
\(4T\), rejecting any already assigned to a live token (there are at
most \(2T-1\) live tokens). Before any operation sequence independent
of priority information, retained priorities are a uniform injection,
so the usual expected logarithmic split, join and depth bounds apply.
The replay seeds its priority generator for repeatability. No
untrusted-party timing, state visibility, or randomness claims are
made. Consequently the field/structural work is \(O(d^3\log(T+1))\)
expected per edit, link, or cut, with the metadata ingestion and
reclamation terms from the general theorem. The retained words are
\(O(hd+Td^2+D)\). For arbitrary-degree topology, use the general theorem,
not this implementation.

Place these files beside \`topology_reference.py\` and replay using
\`python3 replay_path_backend.py\`. The independent comparator builds
the original epoch/secret column system, while literal traversal
checks token order after reversals and exact component counters.
The final replay checks 13,920 rank snapshots on 240 path forests
(3,093 links, 2,459 cuts, 8,368 row edits, 801 path reversals,
and 733 duplicate insertions).
A 4,096-epoch path pins distinct synthetic endpoint polynomials,
then repeatedly cuts and rejoins at different positions, with
known analytic restoration and failure states. No Lean, real data
or deployments.
