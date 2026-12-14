# Verification of PR #171

**PASS** for the one-chord counterexample to [Conjecture 7 of Cames van Batenburg, Kang and Pirot](https://arxiv.org/html/1903.06087#S1). For every integer $k\ge3$, a finite simple graph of maximum degree $d=2k-2$ avoids $C_{2k}$ and has $kd-1$ edges, all in one strong clique. The conjectured cap is smaller by exactly $k-2$.

[Lean theorem](lean/MathProofs/EvenCycleStrongClique/Main.lean) · [Proof map](lean/docs/even-cycle-strong-clique.md) · [Paper](preprints/even-cycle-strong-clique/paper.pdf) · [TeX](preprints/even-cycle-strong-clique/paper.tex)

## Statement fidelity

I checked the paper's definition and conjecture in Section 1. The statement concerns arbitrary $C_{2k}$-free graphs. The authors discuss sharpness starting at $2k-2$ immediately after the conjecture. This boundary is enough for a refutation even if the bound is read with that lower cutoff.

* `OneChordFamily.boundary_counterexample` takes only $k$ and $3\le k$. Its conclusion exhibits a finite type and a simple graph. A vertex on the small side attains the degree cap, giving equality for Mathlib's `G.maxDegree`.
* The forbidden object is a closed `G.Walk` satisfying `IsCycle` and having length $2k$. Chords are allowed. A cycle cannot visit a leaf, and its vertices on the small side can cover at most $2(k-1)$ edges. Two distinct cycle edges would then have to be the single added chord.
* Every pair of edges shares an endpoint or has adjacent endpoints. The theorem uses both the repository's `CCKP43.IsStrongCliqueSet` and Mathlib's `lineGraph.edist ≤ 2`. A strong clique consisting of all edges realizes the graph's strong clique number.
* The [original proof](research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean) used an injection of edge labels, enough for a strict violation. The integrated proof also shows that every unoriented edge has a label. Thus the count $d(k-1)+1+2(d-k)$ is exact for the general construction, and the theorem gives the exact excess as well as the strict inequality.

For $d\ge k$ the excess is $(k-2)(2k-1-d)$. The same construction attains equality at $2k-1$ and falls below the target thereafter. No global extremal value, bipartite counterexample, priority claim or refutation for a larger degree threshold follows. The dossier's passing reference to another triangle-free construction is outside the one-chord claim. The [separate eight-cycle result](VERIFY-157.md) is consistent with the degree-six example and is not a dependency.

## Independent finite checks

I constructed adjacency sets directly, checked maximum degree, tested that every pair of line-graph vertices has intersecting closed neighborhoods, and searched simple paths up to length $2k$ by visited-vertex mask and last vertex. Starting each search at the least vertex of a prospective cycle removes duplicate starting points. All seven cases had a cycle of length $2k-1$ and none of length $2k$.

| $k$ | $d$ | Vertices | Strong edges | Proposed cap | Difference |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 4 | 8 | 11 | 10 | 1 |
| 4 | 6 | 13 | 23 | 21 | 2 |
| 5 | 8 | 18 | 39 | 36 | 3 |
| 6 | 10 | 23 | 59 | 55 | 4 |
| 7 | 12 | 28 | 83 | 78 | 5 |
| 5 | 9 | 21 | 45 | 45 | 0 |
| 5 | 10 | 24 | 51 | 54 | −3 |

## Build and trust checks

I started from the draft's head `d07694461fc06a40e417fdf09cc62a88ad5baa9c` and incorporated master `379cd50b7e949009bb884ae26d104fb4b3dbe52b` in `21dca323cd0fad5c22eafba6e02af62d20c58b4a`. All three original dossier checksums match. The historical standalone source and Lean 4.34.1 log remain unchanged. The fresh verification covers the integrated Lean modules at the repository pin.

* Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine dependency revisions matched the manifest. The scoped sources came from commit `0c2249118a67e5c96613fd8494499041d7c8780c`, with family tree `a21d7b0e3b1fdfd0dad146e80a4de8fa3d72e447`.
* I built `MathProofs.StrongCliqueMatching.Basic` and the three `MathProofs.EvenCycleStrongClique` modules from source into an empty output directory, with `-DwarningAsError=true` and only pinned package outputs available initially. No occurrences of `sorry`, `admit` or `native_decide` were found in the family, its local dependency or the dossier Lean file.
* `Lean.collectAxioms` checked 119 family declarations, including 97 theorem entries, plus 92 declarations in the local dependency. The family and `#print axioms OneChordFamily.boundary_counterexample` use only `propext`, `Classical.choice` and `Quot.sound`.
* A missing-module negative control was rejected. One-core `leanchecker --fresh -v MathProofs.EvenCycleStrongClique.Main` replayed the imported environment successfully. The local checks used the shared build lock and disk guard.

## Paper checks

Two isolated runs of `pdftex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex` produced byte-identical PDFs. I inspected the rendered pages and checked the committed files against those outputs.

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `62d5a6110f85219b130c0899bd8a9d5aa24cb4968a1163b9ca46affe1c53c6f5` |
| `paper.pdf`, 2 pages | `66cf9158fc79f17f7f6ff834cad210e7d4c4954b4a82d170a45cac027fdae6d9` |
