# Strong cliques in graphs without an eight-cycle

**WIP — kernel replay pending.** The input was draft PR #157 at
`2bbab387c40d95c5a4e11f11c43cc65ce3ce3e6a`. The working branch incorporates
`master` at `4d8225c75e3daecab390c67541c1842af5ed523a` via
`e7860f632c2d7e9d6e00d4d842ee28cc056d2753`.

## Claim and scope

[The original profile](research/dossiers/c8-strong-clique/EXACT-DEGREE-PROFILE.md)
is the maximum number of edges of a strong clique at each natural degree
cap. The values through six are 0, 1, 5, 10, 14, 19, 23. For every
`d ≥ 7` the formula is `7*d - 21`. At six a graph with maximum degree
exactly six has 23 strong edges, exceeding the proposed 21 in
[Conjecture 7](https://arxiv.org/abs/1903.06087) with cycle length eight.
The numerical profile makes no assertion of uniqueness, priority, or
edge-colouring bounds.

In [Profile.lean](lean/MathProofs/C8StrongClique/Profile.lean),
`sizes d` ranges over finite vertex types and simple graphs `H ≤ G`.
The degree cap is imposed on the host `G`. The forbidden object is a
`G.Walk` satisfying `IsCycle` and having length eight. Chords are allowed.
All pairs of `H`-edges must intersect or have an ambient joining edge.
The quantity optimized is the cardinality of the unordered edge finset of `H`.

The top-level statement in [Final.lean](lean/MathProofs/C8StrongClique/Final.lean)
is `C8Profile.exact_profile (d : ℕ) : IsGreatest (sizes d) (target d)`.
It requires both an attainable value and the unrestricted upper bound.

## Proof map

- [Small](lean/MathProofs/C8StrongClique/Small.lean) counts the two neighborhoods of a fixed edge at caps at most two. It also combines all the witnesses and counts the clique with private leaves exactly.
- [Skeleton](lean/MathProofs/C8StrongClique/C8Skeleton.lean) embeds a seed in each matching support. [Completion](lean/MathProofs/C8StrongClique/C8Completion.lean) branches on the remaining edges. [Normalization](lean/MathProofs/C8StrongClique/Normalization.lean) transfers the induced adjacency and the selected matching back through a pair-preserving permutation for three through six pairs.
- [Reduction](lean/MathProofs/C8StrongClique/Reduction.lean) chooses the support of a largest matching in the clique. The seven-pair seed forces a seven-vertex clique covering every selected edge. [The six-pair check](lean/MathProofs/C8StrongClique/C8MatchingSixCount.lean) restricts spokes to at most seven roots and counts their residual degrees.
- [Counting](lean/MathProofs/C8StrongClique/Counting.lean) bounds outside edges at each matched pair. Opposite ends with distinct outside neighbors would give a larger matching. The row lookup checks full ambient adjacency, including absent edges.
- [Roots](lean/MathProofs/C8StrongClique/Roots.lean) bounds the number of distinct outside neighbors at a root by examining their forced contact patterns. [Special](lean/MathProofs/C8StrongClique/Special.lean) checks simultaneous contacts at multiple roots. [Geometry](lean/MathProofs/C8StrongClique/Geometry.lean) covers two five-pair configurations.
- The three- and four-pair completion trees and the paired counts for three through five pairs were generated afresh. The original dossier supplied the skeleton argument, the five- and six-pair completion data, the six-pair weights, the geometric arguments and the witnesses. All proof inputs needed at compile time are Lean source files in [C8StrongClique](lean/MathProofs/C8StrongClique/). Dossier scripts were never executed.

## Independent numerical checks

I enumerated matching extensions and completed the surviving seeds in a
second edge order, identifying graphs by matching-preserving permutations.
Each new edge was checked for a closing path of length seven. The leaf
count includes repeated graphs reached from distinct seeds.

| Matching size | Seeds | Surviving leaves | Support representatives | Cap range of paired count | Extra cases |
|---:|---:|---:|---:|:---|---:|
| 3 | 4 | 2,048 | 111 | 3–5 | 21 |
| 4 | 15 | 103,098 | 2,637 | 3–10 | 65 |
| 5 | 19 | 15,590 | 471 | 3–17 | 21 |
| 6 | 3 | 268 | 14 | weighted at 6 and 7, then linear | — |

I checked the single-root exclusions, joint contacts, and the six-pair
weight inequalities separately. The finite examples at caps 3–6 have
respectively 7, 9, 12 and 13 vertices, with 10, 15, 23 and 23 ambient
edges. Direct simple-path search found no eight-cycle. The chosen strong
edge sets have 10, 14, 19 and 23 edges.
