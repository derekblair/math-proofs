# Order 62, support 28: four degree-nine exceptions

In the order-62 setting of [PR #179](https://github.com/derekblair/math-proofs/pull/179), no selected edge-minimal triangle-Ramsey graph on 28 active vertices can have degree-nine exceptional set of size four and all other degrees eight. This is a finite exact calculation with written reductions, not a Lean proof. With the companion degree-triple exclusion and the existing zero/single/pair exclusions, this closes surplus four, not support 28 as a whole.

## Input and reduction

Use the [support-28 surplus-four atlas and independent-exception argument](../erdos151-support28-surplus-four-exception-configurations/PROOF.md) and the packet and completion exhaustiveness arguments in sections 1–4 of [the support-29 dense quartet](https://github.com/derekblair/math-proofs/blob/867913c/research/erdos151-support29-quartet-all-dense/PROOF.md). The latter arguments transfer with the replacements below. In particular they only use the degree-nine and degree-eight restrictions, the ambient codegree cap, the three-ordinary-incidence bound, and the complete allowable charts. No withdrawn uniqueness assumption is needed. An edge's type is its *selected* codegree, 2, 3, or 4; high means 4.

For clarity, the ordinary atlas thresholds at support 28 and surplus 4 are 4 at f=8 and 2 at f=9. Regeneration gives seven ordinary and 53 raw exceptional links; at f=9 the protected-wing theorem discards the shared-four high-slot pairs, leaving 49 exceptions. The seven ordinary types have either zero or exactly two high slots. An ordinary vertex incident to any high edge therefore has exactly two high neighbors in total, with zero, one or two exceptional parents. In each exceptional chart, if three high slots are present they span at most one edge (checked on the new atlas). This is the same property used in the support-29 packet; no stronger property of its smaller atlas is assumed.

The empty exception graph is already excluded by the independent-exception result; K4 is forbidden. For every other untyped exception graph the controller fixes one representative, then enumerates the assignments of types 2, 3, 4 on its edges modulo its vertex automorphisms. An independent control enumerates every one of the 4^6 words on the six unordered pairs, with zero as absence, and takes canonical words under all 24 vertex permutations. The two rosters coincide after the empty and forbidden complete graph are removed.

## Exact computation

The two packet enumerators use the same exhaustive high-skeleton roster: ordinary vertices with two exceptional parents are grouped by their nonadjacent parent pair; those with one or no exceptional parent give the paths and possible cycle of the ordinary high graph. They enumerate marked reciprocal bridges, receiver packets and spare-low graphs as in sections 1–3 of the pinned proof. Known exceptional-edge types force their occupied slots and the resulting signs. Ordinary link types can then be assigned to every known high vertex; every endpoint gluing must agree on the same signed partial graph. The controller compares the full signed seed words before fixed-exception signed-isomorphism reduction. The same atlas/chart inputs are used in both modes. The completion procedure seals a vertex's induced chart by injecting known neighbors, then filling remaining slots with either a still-available known identity or a fresh one. Fresh identities use first-occurrence order, which only discards relabelings. It matches edge types reciprocally, preserves signed adjacency and nonadjacency, and excludes a branch only for an inconsistent chart, degree, codegree, forbidden clique, or necessary global count. The second mode omits one forced-neighbor propagation. See the pinned support-29 argument for the completeness of these steps and the pinned positive Fano control included in each run.

A nonzero cap count would indicate a skipped attempted fresh identity past size 28. Every cap count is zero. The largest partial graph visited has only 23 vertices. The 16 fully sealed branches in each matching-44 replay have at most 22 vertices; because each of their charts is sealed they cannot have selected neighbors outside the component. Any graph minimal for the triangle-Ramsey property has connected active support: otherwise each proper edge component admits a triangle-free two-edge-coloring, whose union colors the whole graph. Thus a sealed smaller component is not a candidate. No completion of size 28 is returned.

| Exceptional graph | Typed orbits | Signed reps (summed) | Mode 0 nodes | Mode 1 nodes |
|---|---:|---:|---:|---:|
| Single edge | 3 | 35 | 557 | 575 |
| Two adjacent edges | 6 | 130 | 171389 | 176902 |
| Two disjoint edges | 6 | 3174 | 499092 | 517701 |
| Triangle plus isolated vertex | 10 | 381 | 18762 | 19548 |
| Star | 10 | 269 | 818885 | 827941 |
| Three-edge path | 18 | 1674 | 569514 | 592232 |
| Four-cycle | 21 | 2839 | 1063094 | 1073583 |
| Paw | 54 | 915 | 232151 | 238162 |
| Diamond | 81 | 824 | 31352 | 32108 |

Run `bash replay.sh` from the packet. It regenerates both charts from the sibling support-two packet, verifies the source and atlas hashes, replays every family in both modes, diffs its complete log, and checks the independent roster. The result applies to surplus four only; no bound is claimed for higher-surplus cores, for order 62 alone, or for the unbounded conjecture.
