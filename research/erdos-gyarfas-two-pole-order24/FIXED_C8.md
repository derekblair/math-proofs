# Same exact search with a tighter terminal C8 predicate

The only source differences from `shard.cpp` are the local path-predicate body
and the call's compile-time length. For a current vertex v with distinct reserved
end e and a bitmask used containing the path vertices and e, a simple continuation
of exactly two edges v-w-e exists iff w is in both adjacency masks and outside
used. This is precisely the baseline's one recursive iterator followed by its
last-edge check. For each length greater than two, both sources iterate the same
unused neighbors and append one at a time, so induction gives identical truth
values for all invocations of length seven, not only for tested states. All graph
pruning, the labelled child lists, edge mask states, leaf tests, manifest/cursor
format, and coverage are thus identical. Inlining is the only other change.

An entire heavy order-19 subtree yields byte-identical final cursors:
114,125,269 nodes, 16 terminal candidates, no survivor (10.631 vs 7.373 CPU
seconds). Five transferred genuine order-24 mid-run cursors (including one
which completed) likewise agree byte-for-byte after an equal 20M per-root
budget (7.410 vs 5.687 aggregate CPU seconds).
