# Strong cliques in C₁₀-free graphs

[Paper](../../preprints/c10-strong-clique/paper.pdf) · [Lean entry point](../MathProofs/C10StrongClique.lean) · [Verification](../../VERIFY-183.md) · [Dossier](../../research/dossiers/c10-strong-clique/)

Import `MathProofs.C10StrongClique` and open `C10Profile`. The [definitions](../MathProofs/C10StrongClique/Profile.lean) use a finite vertex type and simple graphs H ≤ G. The members of `sizes d` count the selected edges of H. Strength permits an endpoint equality or an edge **of G** between endpoints. G has maximum degree at most d, and `Free G` excludes any closed walk satisfying `IsCycle` with length ten. Chords are allowed. Decidable adjacency supplies finite edge sets.

## What can be applied directly

| Declaration | Result |
| --- | --- |
| `attained d` | `target d ∈ sizes d` for every natural d |
| `exact_verified d h` | `IsGreatest (sizes d) (target d)` if `d ≤ 4 ∨ 11 ≤ d` |
| `exact_tail d h` | `IsGreatest (sizes d) (9*d-36)` if `11 ≤ d` |
| `Scaffold.large_matching` | Eight or more disjoint selected edges force d ≥ 8 and the desired upper bound at **any** cap |
| `exact_iff d` | The exact result at d is equivalent to excluding `Obstruction d k` whenever `remaining d k` |
| `profile_iff` | The same equivalence for the full proposed profile |

The last two results are reductions. No theorem here asserts the proposed upper bounds unconditionally throughout 5 ≤ d ≤ 10.

## Reading the proof

The links below point into [the C10 modules](../MathProofs/C10StrongClique/). The earlier [C8 library](../MathProofs/C8StrongClique/) supplies matching and graph infrastructure, small witnesses and the elementary upper bound through d = 2. The C10 argument imposes no condition on eight-cycles.

* **§§1–2.** [Lower](../MathProofs/C10StrongClique/Lower.lean) assembles the circulant at cap four, [two hubs](../MathProofs/C10StrongClique/TwoHubs.lean) at caps five through eight, and [the nine-clique with private leaves](../MathProofs/C10StrongClique/Nine.lean) from cap nine. [Cubic](../MathProofs/C10StrongClique/Cubic.lean) rules out eleven edges in a subcubic host by counting around a selected edge.
* **§§3–4.** [Barrier](../MathProofs/C10StrongClique/Small/Barrier.lean) adds universal vertices and uses Mathlib’s Tutte theorem to find a deletion set and pieces. [Density](../MathProofs/C10StrongClique/Density.lean) bounds the edges on 10, 11, 12 and 13 vertices by 37, 42, 50 and 57. [Budget](../MathProofs/C10StrongClique/Small/Budget.lean) sums the resulting bounds. [Cover](../MathProofs/C10StrongClique/Cover.lean) settles the six-vertex cover at cap eleven using a pentagon of nonedges.
* **§5.** [Range](../MathProofs/C10StrongClique/Range.lean) bounds the maximum matching size of a possible violation. [Ports](../MathProofs/C10StrongClique/Ports/Main.lean) bounds selected edges at (d,k) = (4,5), (5,6), (6,6) and (7,7). [Spokes](../MathProofs/C10StrongClique/Ports/Spokes.lean) handles the saturated six-clique.
* **§6.** [Scaffold](../MathProofs/C10StrongClique/Scaffold.lean) justifies extending the matching by one pair. [Stages](../MathProofs/C10StrongClique/Stages.lean) and [Realization](../MathProofs/C10StrongClique/Realization.lean) prove coverage through nine pairs. [Seven](../MathProofs/C10StrongClique/Seven/Main.lean) handles forty representatives by ordered exclusion and the last by a direct count.
* **§7.** [Fan](../MathProofs/C10StrongClique/Fan.lean), [Exterior](../MathProofs/C10StrongClique/Exterior.lean) and [Split](../MathProofs/C10StrongClique/Split.lean) bound the edges around seven clique centers and an eighth pair. [Tail](../MathProofs/C10StrongClique/Tail.lean) combines the three matching ranges for d ≥ 11.
* **§8.** [Compression](../MathProofs/C10StrongClique/Compression.lean) selects exactly one more than the target and restricts both graphs to the selected endpoints. Every other selected edge touches a maximum matching, so the order is at most the number of edges plus k. The [entry point](../MathProofs/C10StrongClique.lean) narrows the list further and proves both directions of the equivalence.

## Certificate data

The adjacency rows in [Banks](../MathProofs/C10StrongClique/Banks.lean) are binary masks. A one bit in position j of row i requires the edge ij. The stage data supply either an explicit cycle or a relabelling respecting paired endpoints for each extension. The lists have lengths 1, 1, 4, 19, 238, 236, 41, 4 and 1. Only coverage is needed. Neither irredundancy nor an external classification is assumed.

The [seven-pair rules](../MathProofs/C10StrongClique/Seven/Rules.lean) use earlier exclusions and paths to bound the ambient support, followed by a count for each choice of primary endpoints. The [small-cap checker](../MathProofs/C10StrongClique/Ports/Branch.lean) splits on both outcomes of a proposed ambient edge. Its [terminal bound](../MathProofs/C10StrongClique/Ports/Bound.lean) charges possible internal edges and degree slots. [Path witnesses](../MathProofs/C10StrongClique/Ports/Paths.lean) use four bits per vertex. The local decision proofs use kernel reduction, and soundness connects the finite tests to arbitrary ambient graph orders. None of the search programs or transcripts in the dossier forms a proof premise.
