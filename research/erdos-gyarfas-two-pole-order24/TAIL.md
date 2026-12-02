# Exact parallel continuation after the original frontier skews

Use only after all baseline workers have stopped. Leave the parent frontier and
all parent cursors unchanged from the successful split onward. This is a
performance refinement, not a new search or graph test.

```sh
python3 tail.py init live24 live24tail
python3 driver.py live24tail --workers 7 --seconds 120 --budget 20000000
python3 tail.py audit live24 live24tail --strict
```

The original run expands exactly one node per step. Before its first expansion,
a shard's pending stack is its singleton original frontier root. One step removes
a pending node and replaces it with all admissible children in reverse traversal
order, or with nothing if the node is terminal/pruned. This preserves the invariant
that the pending stack is an antichain of disjoint subtrees and its union comprises
exactly the unprocessed part of that shard. Therefore the concatenation of all
pending stacks, in increasing parent shard ID and recorded stack order, is an exact
global residual frontier. Past computations cannot occur in its descendants,
and different residual subtrees cannot share a search-tree node.

The splitter first verifies the original deterministic manifest and literal parent
roots using the same `shard audit`, then takes all existing parent locks. It records
SHA-256 of the full manifest, each complete parent cursor, and each child row
together with its original parent shard and zero-based pending-stack offset.
The splitter writes a staged directory and renames it only after writing all rows.
The new manifest's paths are fixed-width synthetic identifiers for the driver;
they are not original DFS paths. Do not pass the tail directory to bare `shard
audit`; use the paired `tail.py audit` to replay anchor identity and the bijection
of exact serialized pending stack rows to physical tail roots. The same executable
descends each physical tail root and atomically checkpoints, with no graph-rule
change. Parent counts are accounted once, then all exact child cursor counts are
added. Parent prep counts are not double counted. Snapshot checks literal found
witnesses independently; strict receipt fails on a surviving witness, any incomplete
tail root, altered parent anchors, or any changed/missing initial tail root.

The complete n17 control matches original and split **21,171,748 expanded nodes**
and zero leaf candidates. The split occurs with 5,071 parent steps already committed
and 363 physical tail roots. It also checks strict mode rejects the unfinished run.
Original and split slice counts need not match.

Nonzero terminal-count control: restore original order-19 shard 46 to an
early 100,000-node prefix while leaving the other 63 verified original shards
closed. Re-split its 28 pending states. The tail gives exactly 114,025,269
remaining nodes and 16 remaining C4/C8-free leaves. Combined with the frozen
parent, both schedules then agree in 237,751,315 expanded nodes, 20 leaves,
and 193 BFS prep steps. Altered parent-cursor bytes and altered literal
tail-root bytes each independently cause audit failure.

The manifest audit reconstructs the original cut; the residual audit binds to
exactly the persisted pending stack of the trusted search executable. Cursor
hashes alone do not prove that the executable did the counted work; rerunning the
provided exact executable or independently reproducing the search is the intended
computational verification.
