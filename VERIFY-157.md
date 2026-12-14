# Strong cliques in graphs without an eight-cycle

**PASS.** The claimed profile holds for all natural degree caps. Lean proves
both the upper bound and attainment unconditionally. A fresh build and
single-core kernel replay passed for all 123 modules.

The input was draft PR #157 at
`2bbab387c40d95c5a4e11f11c43cc65ce3ce3e6a`. The working branch incorporates
`master` at `4d8225c75e3daecab390c67541c1842af5ed523a` via
`e7860f632c2d7e9d6e00d4d842ee28cc056d2753`. It also includes the subsequent
`master` tip `1b5b27b92b65a74729239bc75202a4b1fa0a23c7` via
`13b1bf07a90363834e64c5d483e14dcb79807deb`. Only the catalogue needed
conflict resolution. The final update from `master` at
`17fa64c155a015b3d83be2738fa33bdbc5b71d82` was incorporated via
`6b528c7ca620612d21543fad8cab271862c80a14`. Both the proof and preprint
stayed byte-identical through these updates.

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
Its only parameter is the degree cap. Membership in `sizes d` proves
attainment, and the upper-bound component applies to every such pair.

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

## Lean verification

The checked Lean sources are those at
`af2b50b00b67d46378a5523c90479a5df0ffa771`. Lean is pinned to 4.35.0
(`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib to
`56a005855ea17e0b0958f73ec801ae140b0a1679`. All dependency revisions
matched `lean/lake-manifest.json`.

I rebuilt all 123 modules from source in dependency order with a new,
empty output directory. The search path contained this directory and
the pinned dependency libraries. Each invocation used the following
form from the repository root, with the output path mirroring the
module name.

```sh
lean -j4 --trust=0 -DwarningAsError=true -R lean -o "$object" "$source"
```

Every invocation exited 0 with an empty diagnostic log. The module set
was exactly the import closure of `MathProofs.C8StrongClique`. The scan
of these files found zero occurrences of `sorry`, `admit`, `native_decide`,
or custom axiom declarations. The SHA-256 checks of all sources passed
before and after compilation.

The following probe ran with `--trust=0 -DwarningAsError=true` on both
the development and fresh outputs. Both runs exited 0 with identical
results.

```lean
import MathProofs.C8StrongClique
#check C8Profile.exact_profile
#print axioms C8Profile.exact_profile
#print axioms C8Profile.attained
#print axioms C8Profile.upper
#print axioms C8Profile.six_exceeds_formula
#print axioms C8Skeleton.book4_covers
#print axioms C8Profile.special4
#print axioms C8Profile.rows4_0_2637
```

```text
C8Profile.exact_profile (d : ℕ) : IsGreatest (C8Profile.sizes d) (C8Profile.target d)
'C8Profile.exact_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'C8Profile.attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'C8Profile.upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'C8Profile.six_exceeds_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'C8Skeleton.book4_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
'C8Profile.special4' depends on axioms: [propext, Classical.choice, Quot.sound]
'C8Profile.rows4_0_2637' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Kernel replay

I then ran the checker against the fresh output with the same dependency
search path. The build and replay held the shared build lock in succession.

```sh
LEAN_NUM_THREADS=1 taskset -c 15 leanchecker --verbose MathProofs.C8StrongClique
```

The checker exited 0 on 14 December 2026 at 06:25:33 UTC. Its 123
replayed module names exactly matched the sorted list of built modules.
All 123 source hashes still matched after replay and the final update
from `master`.

The scoped source manifest has SHA-256
`fa79b904dbda6436fe2161f14c3dfc8b22276b8d6ca50c5a5dc25e0b7e9c76ef`.
To reproduce it from the repository root, run

```sh
find lean/MathProofs/C8StrongClique lean/MathProofs/C8StrongClique.lean \
  -type f -name '*.lean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Preprint

[The PDF](preprints/c8-strong-clique/paper.pdf) has five pages.
I ran three passes of pdfLaTeX from TeX Live 2023 with
`SOURCE_DATE_EPOCH=1797206400` and the flags
`-interaction=nonstopmode -halt-on-error -no-shell-escape` on
[paper.tex](preprints/c8-strong-clique/paper.tex). All three exited 0.
The final log has no warnings or overfull or underfull boxes. I inspected
all five rendered pages and compared both files to the build directory.

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `c8c9230162935554362be446fffc42836f51e1bf9561a811346b54b5c84ec328` |
| `paper.pdf` | `633f9d7631aa0d189d023c8f8c301ec50d15e0f0fa9682a36a37e1459675cc27` |
