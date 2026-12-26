# Order 62, support 28: nonempty nontriangle degree-ten exceptional graphs

In the PR #179 support-28 (10,10,10) degree profile, this packet excludes the two shapes consisting of one selected edge or a two-edge path among the three exceptional degree-ten vertices. The independent and triangle cases are in companion packets.

Use the seven ordinary atlas rows and the 335 protected degree-ten rows at thresholds 6 and 2, respectively, and the same degree-ten packet generator as in the independent case. All centers have high-slot cap five; P-group reciprocal graphs of order at most five are generated exactly as simple max-degree-two triangle-free graphs up to relabeling, independent of whether their parent pairs overlap. H=0 is discarded by the book-degree-three theorem. For these shapes allow all internal types 2,3,4, and apply the same high/low bridge constraints with x high and k low internal exceptional edges, including Q/2+R≤x+D−k. The generator includes every permitted anonymous R-only cycle list, as described in the independent packet. Full signed words agree in the two packet modes; completion respects actual degrees and chart domains. The two completion modes differ in whether they propagate one justified forced-positive rule. The Fano flag positive control remains.

For the one-edge shape its type gives exactly three orbits. For the path shape its two edges can be exchanged, giving precisely the six unordered pairs of types. The independent word checker compares the complete exact case roster, not only totals. There are no cap events or sealed candidates in either completion mode, and the largest partial order is 25. The edge cases have 10, 180, 1783 signed representatives for types 2, 3, 4, and the six path cases have 625 in aggregate. Representative counts are sums over distinct status cases.

| Shape or type | Mode zero nodes | Mode one nodes |
|---|---:|---:|
| Single edge 2 | 22744 | 23062 |
| Single edge 3 | 7517580 | 7663513 |
| Single edge 4 | 262899 | 266238 |
| Two-edge path, all six words | 13662571 | 13867495 |

Run `bash replay.sh` to regenerate both atlases and exact-diff all four scoped proofs. Only the two stated exceptional shapes are excluded here; there is no Lean claim.
