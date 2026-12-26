# Link/cut privacy metadata on a changing refresh forest

The [fixed-topology dynamic audit](DYNAMIC-FOREST.md) accepts edits at
existing banks only. Here the graph of listed difference banks itself
may change. Its vertices are fixed public epoch identifiers, and at
each instant its allowed difference-bank edges form a forest. A
`link` inserts a bank between distinct components, optionally populated
with indexed public sites; a `cut` removes an existing bank and its rows.
Direct banks persist. Individual rows at extant banks can be added or
removed, with multiplicities. The input is observation **metadata** only.

**Theorem.** For \(T\) epochs, \(d=k-1\ge1\), \(h\) indexed public nonzero
sites, and \(D\) currently occupied (bank, site) keys, an affine top-tree
index decides current feasibility in constant time, with
\(O(hd+Td^2+D)\) retained words. Each link, cut, or record edit uses
\(O(d^3\log(T+1))\) structural/field work (plus the input and dictionary
work detailed below). This is a theorem using a specified dynamic-tree
backend; the accompanying exact replay does **not** implement that
logarithmic backend.

## One edge per bank, including direct banks

Let \(z_v\in F^d\) represent coefficient increments at epoch \(v\), with
the hypothetical secret increment normalized to 1. Write
\(b_x=(x,x^2,\ldots,x^d)\). A direct observation at \(v,x\) gives
\(b_xz_v=-1\), and a difference observation at a listed pair \(u,v\) gives
\(b_x(z_v-z_u)=0\). A nonzero compatible secret increment always rescales
to 1. The resulting affine system is feasible exactly when the stated
[statistical privacy](PROOF.md) condition holds for the listed transcript
model.

Attach an additional permanent private **graph vertex** \(v'\) to
every \(v\) by one edge \(vv'\). Dummy vertices are constructed indices,
not private user information. Store all of \(v\)'s direct observations
as the label of \(vv'\); they constrain \(z_v\) only, not the unconstrained
dummy variable \(z_{v'}\). All real forest-edge labels hold the
corresponding difference rows. Thus every row appears exactly once,
and every augmented component has at least one edge even when the
original epoch is isolated. This also avoids relabeling a high-degree
epoch in many clusters. Never cut the dummy edges.

A direct bank needs only \(d+1\) distinct active sites in its label:
that many roots are inconsistent for a polynomial of degree at most
\(d\) with constant 1. A difference bank needs only \(d\) active sites:
its polynomial also has root 0, so \(d\) further distinct nonzero roots
force the zero polynomial. The bank dictionary retains all counts to
restore redundancy correctly after deletions; an active list provides
the first needed sites without scanning all occupied keys.

## Top-tree callbacks

Use Alstrup, Holm, de Lichtenberg and Thorup's
[dynamic top-tree theorem](https://arxiv.org/pdf/cs/0310065),
Theorem 1 and Section 2.1 (and the topology-tree implementation in
Section 6). Its forest of binary cluster trees has logarithmic height
and linear space. Each link, cut, or expose uses \(O(\log T)\) joins
and splits and \(O(1)\) singleton creations and destructions. The
theorem also accounts for boundary changes during an expose by
destroying/rebuilding affected clusters in the specified callback
order. A top-tree cluster is a connected edge-induced subtree with at
most two boundary vertices; sibling clusters have disjoint edge sets
and share exactly one vertex. Use parent pointers and the logical
dummy-edge handles to find any needed component root in
\(O(\log(T+1))\) time, including after an edge leaf is recreated.

A cluster's summary is either empty or the exact affine projection of
the constraints on its edges onto its boundary variables. A singleton
label uses at most two variables in \(F^d\); eliminate any endpoint that
is not a boundary. For a join, embed the two child summaries in the
union of their boundary lists (at most three distinct \(d\)-vectors):
the common vertex is a boundary of both children. Intersect the
summary constraints and project away all variables not in the new
boundary. Any retained tuple extends to both child interiors, and their
extensions can be glued exactly because the children share only the
common vertex. Gaussian elimination in forgotten-columns-first order
does the join in \(O(d^3)\) field operations and stores \(O(d^2)\) words.
No approximation or leaking row value is used. Split and destroy can
discard their own summaries; the retained children already summarize
their original constraints. The base labels, not projected summaries,
are the source of truth if an operation recreates a singleton.

A root is feasible precisely when its summary is nonempty, regardless
of whether zero, one, or two vertices are exposed. Maintain the number
of infeasible roots. Before a link subtract its two old flags, then
add the new root flag. Before a cut subtract its old flag, then add
the two flags found via the original endpoints' permanent dummy leaves.
For a record edit, rebuild the bank singleton and recompute along
its parent path only; adjust the one root's flag. Like link/cut
callbacks, intermediate roots are not externally reported. The root
count being zero answers the global query.

With indexed sites and expected-amortized sparse dictionaries, a link
with \(Q\) initial indexed records adds \(O(1+Q)\) input/bookkeeping
work. If a cut immediately scans/reclaims a discarded bank with \(D_e\)
distinct keys, add \(O(D_e)\) time for that reclamation; over a sequence
it can be charged to those records' earlier insertions, or the bank
can use a separate reclamation arena. Without treating bank disposal
as free, topology surgery itself still happens in logarithmic work.
The deterministic dictionary alternative adds a logarithmic
dictionary cost per record (balanced search tree plus active list).
Using singleton initial components and replaying, a baseline of \(R\)
records and \(O(T)\) edges can be installed in
\(O(hd+R+Td^3\log(T+1))\) expected field/table work. Bounds are arithmetic
and structural, not hardware timings.

An optional **noncommitting** check of proposed same-site difference
rows between two epochs only needs a boundary exposure: if their
component is the same, use its two-vertex root summary; otherwise take
the product of the two one-vertex summaries. Intersect with the proposed
rows after applying the same cap. Other components use the already known
root flags. The same \(O(d^3\log(T+1))\) field bound applies after capping.
If the pair would close a cycle, this query can still answer the single
hypothetical bank, but accepting it is not covered by the dynamic-forest
theorem. The earlier [sparse-chord query](JOINT-FOREST-CHORDS.md) is a
different, static-baseline model for multiple proposed such pairs.

## Exact synthetic scope

Run `python3 replay_linkcut.py` beside `topology_reference.py`. The arbitrary-
topology reference implements the affine callbacks and root count, but
rebuilds a simple rooted cluster decomposition of affected components
on each link/cut. Its complexity is **not** the theorem's complexity.
The independent oracle builds the original epoch columns and a secret
column and tests ranks by column elimination (no dummies, local row
caps, or cluster projections). The tests also verify every literal
cluster boundary and count component roots independently. A separate
exposed path test checks actual projected tuples from a three-vector
merge against enumeration of its middle epoch's coefficient vector. The
final replay covers 14,300 rank snapshots across 260 forests,
including 2,379 links, 1,773 cuts, and 10,148 record edits, plus
1,024 exhaustive two-epoch topology snapshots and 1,350 exposed
three-vector merge checks.

No real observations, key values, deployment, actual secure erasure,
Lean proof, or protections outside the transcript model are claimed.
Deleting modeled rows does not delete an observer's memories. The
theorem is an augmentation of an existing dynamic-tree backend, not
a novelty claim for general dynamic topology or arbitrary matrix rank.
