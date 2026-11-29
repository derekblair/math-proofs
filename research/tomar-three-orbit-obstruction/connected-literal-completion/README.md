# A connected literal auxiliary can force the entire Steiner system

Retain either one of the two literal connected auxiliary resolutions in the public both-connected pair (included as `PAIR-CONNECTED.json`, derived from the Egan–Wanless MOLS catalogue). Allow arbitrary changes to **all other triples and every base role**. In each case, the retained auxiliary uniquely determines the underlying STS(27), even before requiring its completion to be resolvable. Among all compatible base re-resolutions, no third auxiliary can coexist with the retained one. This is an exact obstruction for these two literal auxiliaries only. It does not rule out other connected auxiliaries, arbitrary compatible triples, or order-12 planes. Terminology is as in Tomar [v1](https://hexagonmath.org/pdf/2611.00389v1), Definitions 3.2–3.3.

| Retained index | Allowed missing triples | Omitted parallel classes | Omitted-side resolutions | Retained-side resolutions | All base resolutions | Bases admitting a second | Added aux resolutions | True triples |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 90 | 2,092 | 46 | 2 | 92 | 2 | 2 | 0 |
| 1 | 90 | 2,086 | 44 | 2 | 88 | 4 | 6 | 0 |

Counts are on the fixed point labels, modulo reordering the base roles. The two searches need not represent disjoint sets of bases or underlying systems.

## Unique Steiner completion by forced edges

The retained nine auxiliary classes use 81 distinct triples and cover 243 of the 351 unordered point pairs. Their complement is the 8-regular graph on the same 27 points with 108 edges. Any Steiner completion must partition these edges into triangles; every missing triple is one of its triangles. For these two connected omitted graphs there are 90 triangles initially, both cases.

There is a 36-step certificate: at each step, choose a remaining edge that lies in exactly one triangle under the current remaining edges, and delete the three edges of the forced triangle. Every Steiner completion must use that triangle, so by induction all deleted triangles are forced. After the 36th step there are no remaining edges. This proves uniqueness regardless of whether the completed STS can be resolved. The resulting 36 triangles are exactly the original omitted triples in each input. Independently enumerating every triangle decomposition (without using possible base resolutions or the forced-edge sequence) gives just one in each graph.

## Complete base and auxiliary search

A base resolution preserving a literal auxiliary divides into four omitted-side base roles and nine retained-side roles, with **no mixing**, because the auxiliary must cover all blocks from each off-line base role and none from an on-line one. The retained-side roles are parallel classes taking one block from each of the nine fixed auxiliary classes. Enumerate those and exact-cover their 81 blocks. The two retained-side resolutions in each case are exhaustive. For the omitted side, enumerate every 9-block point partition into allowed triangles, then exact-cover the 108 missing point pairs by four such partitions. This yields 46 or 44 possibilities respectively. Their product with the retained-side choices exhausts all compatible base resolutions.

To look for another line, a candidate auxiliary class must take three omitted-side blocks (since any other projective line meets the retained line at one omitted color), six retained-side blocks, and meet each held auxiliary class in at most one block. Enumerate all such point partitions independent of the base labeling, group by each induced omitted-color mask with nine distinct roles, and keep every exact cover of the support by those rows. Any genuine second line appears in this search; conversely all counted second lines have a projective chart, since their two masks meet in one color. For a possible third line two distinct new masks must meet in one and their chosen resolutions satisfy pairwise ≤1 class intersection; three such four-point masks are always projectively embeddable (concurrent or triangle).

With retained 0, 90 of the 92 bases have no live extra masks and two have one; its only connected literal partner recurs on both. With retained 1, 84 of 88 have none, two have one and two have two. Across these, the connected literal partner appears twice and one additional 3K9 literal partner appears four times. In both cases with two live masks (113 and 3585 in this packet's role order), each mask has exactly one resolution and the same pair of classes repeats block indices 60 and 74. Hence these two potential triples are incompatible. The connected/split positive pair here is a valid literal witness, not a claimed new answer to Problem 8.1.

## Independent replay and proof boundary

- `python3 connected.py` runs the full packed parallel-class-first enumeration. Its candidate extra resolutions use exact point- and block-cover and used-pair bitset compatibility.
- `python3 independent.py` starts by enumerating *all triangle decompositions of the 108 missing pairs* and only then groups them into base roles. Its auxiliary-class generator starts by choosing three omitted-side blocks and six fixed auxiliary classes, rather than starting at a minimum uncovered point. It uses direct class intersections for compatibility and agrees on all 180 base enumerations and their exact live/added counts.
- `python3 generate_peel.py && lean ForcedPeel.lean` checks the literal held triples give the initial missing graphs and the 36 unique-triangle reductions, using ordinary Lean 4.27.0. The generic inference that an edge in a unique remaining triangle forces it is the written induction above.
- `python3 generate_controls.py && lean ConnectedWitnesses.lean` verifies literal Steiner, Kirkman, and compatible auxiliary pair controls with explicit projective charts and forest certificates for the connected and split omitted graphs; a descending parent reaches its component root and all omitted triples stay within their components. `python3 generate_terminal.py && lean Terminal.lean` verifies the repeated-pair obstruction in the two cases with two live masks. The exhaustive 92/88 enumerations are Python, not claimed fully Lean formalized.

No prior assigned seven-line core or general no-plane result is asserted.
