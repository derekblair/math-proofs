# Weight-16 boundary-12 split-5/7: exclusions and one retained facet
 
This is the mixed (8,16) odd-weight, E=41 Q8 slice with all axes
having at least nine crossings and a focal split having nine.
The [split-3/9 result](https://github.com/derekblair/math-proofs/blob/ffff0297ba1450a93732437b1111e2f976d82a4e/research/q8-mixed-c9-w16-b12-parity39-complete/PARITY39.md)
leaves split 5/7 as the last projected weight-16 boundary-12 parity split.
 
* **Degree signature (3,2,2) is excluded.** Pair-count constraints
  eliminate all but one actual shape, up to naming active directions
  and its translated slab. That shape needs a boundary varying in
  exactly four coordinates. The 76 relevant marked boundaries vary
  in six or seven, so none matches. This uses the corrected inactive-axis
  and parallel-pair proof in the v2 package.
* **22 explicit positive-cost marker slots are closed.** Marker 26
  has zero literal matching completions. Two later disjoint packets
  close nine and twelve more. The remaining profiles, including an
  unsearched suffix of marker 82, are not counted as closed.
* **Marker 82 has a positive geometric state.** One tested crossing
  reaches overlap four, and exact meet-in-the-middle affine decoding
  gives one legal pair of facets. Its 41 even squares and the full
  original parity constraints are independently checked. This is not
  a square-free 683-edge graph: the retained-edge statuses and the
  cardinality have not been realized. The mask has exactly two
  ordinary repairs of size at most nine, both of size nine; independent
  verification checks all 1,792 cube squares for both. Neither repair
  is merely a subset split across the original nine projected crossings.
* **No terminal refutation for that state.** The gauge-only front of
  the necessary halo test keeps 768 exact gauge candidates across the
  two repairs. Neither a degree-vector sweep nor a terminal constraint
  solve was run. Authentic local consistency is not a cardinality
  certificate and not an exclusion.
 
Each source-only archive below contains a standalone replay script
and exact control logs, cold-replayed for its own scope. Open its
PROOF.md for the detailed hypotheses.
 
| Packet | SHA-256 |
| --- | --- |
| q8-322-literal-v2-source.tar.gz | 635be753591d4f17fd13903cfd5026da7852d28aba742a5e450d0338947a9cd1 |
| q8-parity57-id26-source.tar.gz | c35286675f84b64f42a667002a58e94a01b836d64ddfcb79954a477ac585f00b |
| q8-parity57-tranche2-source.tar.gz | 0c5e0a4f807970e12fe6766254cc9182d6fa078ab8d1c7b47f08987b4007fa40 |
| q8-parity57-tranche3-source.tar.gz | b47c105be35e52c28708a6564e42b40e095b2304ef6ae82401ba04ab3d31f6e2 |
| q8-id82-single-u4-source.tar.gz | 7273e64860294a21e75a9abf6fe68bb936c6853074ee05067c45afeccc385733 |
| q8-id82-repair9-source.tar.gz | 5ded151dc50d44760d6f5c049b44b67b99872579a9bea372246037361e7d2c4b |
| q8-id82-terminal-design-source.tar.gz | 2fa4ac0461db37a95c413c1d05cd570f77b253b88a8a624ac94bc190927c7d79 |
 
The full split 5/7, nine-crossing case, and unrestricted 682 versus
683 question remain open. None of these packets is a Lean proof.
