# Strong cliques in C₁₀-free graphs

[Paper](../../preprints/c10-strong-clique/paper.pdf) · [Lean entry point](../MathProofs/C10StrongClique.lean) · [Verification](../../VERIFY-183.md) · [Dossier](../../research/dossiers/c10-strong-clique/)

Import `MathProofs.C10StrongClique` and open `C10Profile`. The [definitions](../MathProofs/C10StrongClique/Profile.lean) use a finite vertex type and simple graphs H ≤ G. The members of `sizes d` count the selected edges of H. Strength permits an endpoint equality or an edge **of G** between endpoints. G has maximum degree at most d, and `Free G` excludes any closed walk satisfying `IsCycle` with length ten. Chords are allowed. Decidable adjacency supplies finite edge sets.

## What can be applied directly

| Declaration | Result |
| --- | --- |
| `attained d` | `target d ∈ sizes d` for every natural d |
| `exact_verified d` | `IsGreatest (sizes d) (target d)` for every natural d |
| `exact_five` | At cap five the exact maximum is 22 |
| `exact_six` | At cap six the exact maximum is 28 |
| `exact_seven` | At cap seven the exact maximum is 34 |
| `exact_eight` | At cap eight the exact maximum is 39 |
| `exact_nine` | At cap nine the exact maximum is 45 |
| `Sparse.upper` with `Sparse.all` | At caps 7–9 a maximum matching of size six gives the target bound |
| `Contacts.seven` | At caps 8–10 a maximum matching of size seven gives the target bound |
| `Middle.eight` | At cap eight a matching number at most five gives at most 39 edges |
| `exact_ten` | At cap ten the exact maximum is 54 |
| `exact_linear d h` | `IsGreatest (sizes d) (9*d-36)` if `9 ≤ d` |
| `Scaffold.large_matching` | Eight or more disjoint selected edges force d ≥ 8 and the desired upper bound at **any** cap |
| `no_obstruction d k` | No compressed counterexample exists at any cap or matching number |

```lean
import MathProofs.C10StrongClique

example (d : ℕ) : IsGreatest (C10Profile.sizes d) (C10Profile.target d) :=
  C10Profile.exact_verified d
```

## Reading the proof

The links below point into [the C10 modules](../MathProofs/C10StrongClique/). The earlier [C8 library](../MathProofs/C8StrongClique/) supplies matching and graph infrastructure, small witnesses and the elementary upper bound through d = 2. The C10 argument imposes no condition on eight-cycles.

* **§§1–2.** [Lower](../MathProofs/C10StrongClique/Lower.lean) assembles the circulant at cap four, [two hubs](../MathProofs/C10StrongClique/TwoHubs.lean) at caps five through eight, and [the nine-clique with private leaves](../MathProofs/C10StrongClique/Nine.lean) from cap nine. [Cubic](../MathProofs/C10StrongClique/Cubic.lean) rules out eleven edges in a subcubic host by counting around a selected edge.
* **§§3–4.** [Barrier](../MathProofs/C10StrongClique/Small/Barrier.lean) adds universal vertices and uses Mathlib’s Tutte theorem to find a deletion set and pieces. [Density](../MathProofs/C10StrongClique/Density.lean) bounds the edges on 10, 11, 12 and 13 vertices by 37, 42, 50 and 57. [Budget](../MathProofs/C10StrongClique/Small/Budget.lean) sums the resulting bounds. [Cover](../MathProofs/C10StrongClique/Cover.lean) settles the six-vertex cover at cap eleven using a pentagon of nonedges.
* **§5.** [Range](../MathProofs/C10StrongClique/Range.lean) bounds the maximum matching size of a possible violation. [Ports](../MathProofs/C10StrongClique/Ports/Main.lean) bounds selected edges at (d,k) = (4,5), (5,6), (6,6) and (7,7). [Spokes](../MathProofs/C10StrongClique/Ports/Spokes.lean) handles the saturated six-clique.
* **§5.1.** [Contacts](../MathProofs/C10StrongClique/Contacts/Search.lean) checks transfers to earlier supports and applies the [exterior counts](../MathProofs/C10StrongClique/Contacts/Allowance.lean). [Five](../MathProofs/C10StrongClique/Contacts/Five/Main.lean) excludes 23 edges with five matched pairs at cap five. [Seven pairs](../MathProofs/C10StrongClique/Contacts/Seven.lean) uses one elimination order across caps eight, nine and ten.
* **§5.2.** [Dense](../MathProofs/C10StrongClique/Middle/Dense.lean) bounds a graph of order eleven and the contacts of an outside vertex with a dense nine-vertex set. [Eight](../MathProofs/C10StrongClique/Middle/Eight.lean) applies those bounds to the pieces from the matching decomposition and uses a five-vertex version of the cover argument.
* **§5.3.** [LargePiece](../MathProofs/C10StrongClique/Middle/LargePiece.lean) improves the bounds at orders eleven, twelve and thirteen to 40, 46 and 53. The same [decomposition argument](../MathProofs/C10StrongClique/Middle/Eight.lean) as at cap eight reduces 55 selected edges with matching number at most six to a six-vertex cover. [Pentagon](../MathProofs/C10StrongClique/Middle/Pentagon.lean) and [TenCover](../MathProofs/C10StrongClique/Middle/TenCover.lean) exclude that cover.
* **§§5.4–5.7.** [Six](../MathProofs/C10StrongClique/Six/Main.lean) excludes five matched pairs at caps six and seven. A [cut count](../MathProofs/C10StrongClique/Six/Outside.lean) and a [degree-sum argument](../MathProofs/C10StrongClique/Six/Closure.lean) restrict the possible [pieces](../MathProofs/C10StrongClique/Six/Pieces.lean) to a five-vertex cover. [Paths](../MathProofs/C10StrongClique/Six/Paths.lean) and [Hall’s theorem](../MathProofs/C10StrongClique/Six/Hall.lean) force a cycle on that cover.
* **§§5.8–5.9.** [Minimum](../MathProofs/C10StrongClique/Sparse/Minimum.lean) chooses a maximum matching of size six whose endpoints span the fewest ambient edges. [Rows](../MathProofs/C10StrongClique/Sparse/Rows.lean) compares the support before and after replacing a matched endpoint. [Transfers](../MathProofs/C10StrongClique/Sparse/Transfer.lean) preserve this minimum. [Budget](../MathProofs/C10StrongClique/Sparse/Budget.lean) charges pairs jointly or splits by which rows can be nonempty. [Ordered exclusion](../MathProofs/C10StrongClique/Sparse/Order.lean) handles 235 representatives at caps seven, eight and nine. On the [last support](../MathProofs/C10StrongClique/Sparse/Carriers.lean) two distinct exterior vertices touching different leaves would complete a ten-cycle. [Main](../MathProofs/C10StrongClique/Sparse/Main.lean) combines the two cases.
* **§6.** [Scaffold](../MathProofs/C10StrongClique/Scaffold.lean) justifies extending the matching by one pair. [Stages](../MathProofs/C10StrongClique/Stages.lean) and [Realization](../MathProofs/C10StrongClique/Realization.lean) prove coverage through nine pairs. [Seven](../MathProofs/C10StrongClique/Seven/Main.lean) handles forty representatives by ordered exclusion and the last by a direct count.
* **§7.** [Fan](../MathProofs/C10StrongClique/Fan.lean), [Exterior](../MathProofs/C10StrongClique/Exterior.lean) and [Split](../MathProofs/C10StrongClique/Split.lean) bound the edges around seven clique centers and an eighth pair. [Tail](../MathProofs/C10StrongClique/Tail.lean) combines the three matching ranges for d ≥ 11.
* **§8.** [Compression](../MathProofs/C10StrongClique/Compression.lean) selects exactly one more than the target and restricts both graphs to the selected endpoints. Every other selected edge touches a maximum matching, so the order is at most the number of edges plus k. The [entry point](../MathProofs/C10StrongClique.lean) excludes all possible matching sizes and proves the maximum without an order bound.

## Certificate data

The adjacency rows in [Banks](../MathProofs/C10StrongClique/Banks.lean) are binary masks. A one bit in position j of row i requires the edge ij. The stage data supply either an explicit cycle or a relabelling respecting paired endpoints for each extension. The lists have lengths 1, 1, 4, 19, 238, 236, 41, 4 and 1. Only coverage is needed. Neither irredundancy nor an external classification is assumed.

The [seven-pair rules](../MathProofs/C10StrongClique/Seven/Rules.lean) use earlier exclusions and paths to bound the ambient support, followed by a count for each choice of primary endpoints. The [small-cap checker](../MathProofs/C10StrongClique/Ports/Branch.lean) splits on both outcomes of a proposed ambient edge. Its [terminal bound](../MathProofs/C10StrongClique/Ports/Bound.lean) charges possible internal edges and degree slots. [Path witnesses](../MathProofs/C10StrongClique/Ports/Paths.lean) use four bits per vertex. A [forced contact](../MathProofs/C10StrongClique/Contacts/Forced.lean) consumes a slot at the contact vertex. [Reach](../MathProofs/C10StrongClique/Contacts/Reach.lean) bounds the row when every pair needs a support neighbor. [Cycle](../MathProofs/C10StrongClique/Contacts/Cycle.lean) tests cycles with two outside vertices using five bits per label, with zero and one reserved for the two outside vertices. A branch can discard one of two rows only after ruling out both a common neighbor and distinct neighbors.

In [the six-pair certificates](../MathProofs/C10StrongClique/Sparse/List.lean), each support has twelve labels arranged as pairs (0,1), …, (10,11). The [checker](../MathProofs/C10StrongClique/Sparse/Check.lean) validates an upper graph and row estimates against each required graph. For a missing edge xy with x < y, entry 12x + y of the table either supplies a nine-edge path (index zero) or a one-based index in the preceding list and a packed relabelling. For a swap estimate the mask includes the allowed contacts other than the removed mate. Each omitted contact needs an eight-edge path from the root. The final slot mask is chosen at a leaf of the count. Two cap-seven cases refine this calculation using ordinary edge splits.

The local decision proofs use kernel reduction, and soundness connects the finite tests to arbitrary ambient graph orders. None of the search programs or transcripts in the dossier forms a proof premise.
