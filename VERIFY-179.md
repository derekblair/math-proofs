# PR #179 · Erdős #151 at H = 13

**PARTIAL.** Lean proves the K₄-free transversal bound for n ≥ 67. For orders 63–66 the proof still needs R(3,10) ≤ 41. The new certificates reject 58 labeled residual inputs and all their renumberings. They do not establish exhaustive coverage.

[Paper](preprints/erdos151-h13/paper.pdf) · [Manuscript](preprints/erdos151-h13/paper.md) · [Proof map](lean/docs/erdos151-h13.md) · [Independent finite checks](preprints/erdos151-h13/checks/README.md)

## Scope and provenance

The incoming commit was `2ce3ae429ace9970530e03882ae1697c525a1690`. Merge `dacfea7c2074b4d456bf923de8395b1dfee8961d` incorporated master `c6deddc7dcd84b5b1845a59a65c07b5e27277985` through PR #175. The incoming delta comprised 1,334 files under research. It had no mirrored paper, library import or manuscript entry. The merge preserved the entire incoming dossier, and the manuscript list, Lean tree and preprints matched master before the new entry was added.

The original four library modules and the dossier compatibility fix are in `f3498bb965ec806af1b174a44ce662919bc4e86a`. Merge `fccf1978a7c0b1c00e03491a2ed9c70f8e05e3d5` then incorporated master `4878de56ffe45e21be6515e31cc0b6d5fdceb5c4` through PR #178. Merge `60751cc2e95bc234bf60c9a9b3ca28fb85a97939` incorporated master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through PR #180. Finally, `f1f40ee6771e8a05d2c46618cce7c7e004fd3bf2` included master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` through PR #177. The merges retain all earlier imports and manuscript entries. The family tree `lean/MathProofs/Erdos151` was `3711d9bcb232706ad20e4ce63b49ee1dc3c7b75d` throughout the updates from master.

The formalization starts from `2f2181fcf7681ba8bb579b9e64e1940a43e26857`. Proof commit `45e0f0c2b6a11dd01707f5f5112917db23d87588` has family tree `a1c309dc4310703ab22856472947ff4f5cc6cedc`. The original dossier is unchanged since that revision. The earlier two-anchor proof for n ≥ 65 and the separate square argument at 64 led to one matching argument that works for the cubic case at every order. The final proof uses the matching argument.

The [order-63 overview](research/erdos151-order63-complete/README.md), [order-64 proof](research/erdos151-order64-complete/ORDER64.md) and [argument for n ≥ 65](research/erdos151-corrected-finite-band/through65/PROOF.md) distinguish written proofs from their Lean components. The original [charge lemma](research/erdos151-order63-complete/Charge.lean) assumes conservation, net deficit and local bounds. The [48-vertex file](research/erdos151-order64-complete/Residual48.lean) assumes the Ramsey property and proves separate consequences. Neither proves the headline. The [corrected band](research/erdos151-corrected-finite-band/README.md) supersedes the order-53 single-cone argument. The later order-61 and order-62 investigations and the unrestricted conjecture lie outside this verdict.

The next proof starts at `2389602ade8944771a87406f7a3f7cb3f01ea08e`. Commit `b2313a6a3d46a383c4a12db680330df6047f5686` contains the audited Lean family tree `b86bddfa8e22c0199d425ee05bed742bf43638df`. The new library code is confined to the existing family. The research dossier, umbrella import and dependency pins are unchanged.

The certificate work starts at `25f9c63dfb4f8243ab97fddf358d44a7118ae816`. Commit `c8dfed994a195eefe9f36a993cb9337e4c5017e3` contains the audited Lean family tree `108ec108901267d70d5203cb8bb472c42e0e42bf`. The branch already contained master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` at verification. Only the mirrored family, paper and documentation changed.

## Comparing statements

Use the [pinned definitions](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/README.md). H(n) is the largest size of an independent set guaranteed in every triangle-free graph on n vertices. A transversal meets every inclusion-maximal clique of size at least two. The target for a K₄-free host G is

$$ n ≥ 63, \qquad H(n)=13 \quad\Longrightarrow\quad \tau(G) ≤ n-13. $$

Here n is the full vertex count, including isolates. There is no assumption that H(63) or H(64) actually equals 13. `H13 V` means the size-13 guarantee holds on V and the size-14 guarantee fails. `reduced_bound` needs only the first guarantee. The complement of a set containing neither a triangle nor an original lone edge meets the required cliques. Lone status is always measured in G, even after deletion.

The [graph definitions](lean/MathProofs/Erdos151/Graph.lean) use finite sets of vertices of the original host. In particular `Transversal` quantifies over actual inclusion-maximal cliques. The proof uses a neighborhood at a vertex of degree at least 13 and an augmented color in the good-coloring case. For the remaining bounded noncolorable case it selects a minimal subgraph by edge deletion on the same type of vertices.

## Remaining hypotheses

[Transfer](lean/MathProofs/Erdos151/Transfer.lean) proves the following theorem without a Ramsey parameter.

```lean
Erdos151.bound_from_67 {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 67 ≤ Fintype.card V) (h : Erdos151.H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Erdos151.Transversal G T
```

For n ≥ 63, [Main](lean/MathProofs/Erdos151/Main.lean) proves the same conclusion in `bound_from_41` assuming

```lean
∀ R : Finset V, R.card = 48 → Erdos151.RamseyOn R 41 10
```

This is the original `RamseyData.at41` field. The older `reduced_bound` still accepts both fields for compatibility. The proof no longer uses `at28`. [RamseyOn](lean/MathProofs/Erdos151/Colors.lean) quantifies over all simple graphs on V and all subsets of the specified size. An axiom audit does not discharge explicit theorem parameters.

### What is proved about the Ramsey numbers

[RamseySix](lean/MathProofs/Erdos151/RamseySix.lean) proves R(3,6) ≤ 18 by the disjoint rows argument in [Kejriwal, §4](https://arxiv.org/pdf/2612.04412#page=6), after Cariolaro. [RamseyEdges](lean/MathProofs/Erdos151/RamseyEdges.lean) proves R(3,t) ≤ 24, 30, 37, 45 for t = 7, 8, 9, 10. It checks supporting lines for lower bounds on edge counts by kernel reduction. Each line uses only the preceding bounds and the identity obtained by summing the closed-neighborhood deletions. The special exclusion at size 18 is proved separately. An independent arithmetic pass also checked 951 applicable degree inequalities.

[RamseyRoot](lean/MathProofs/Erdos151/RamseyRoot.lean), [RamseyCount](lean/MathProofs/Erdos151/RamseyCount.lean) and [RamseyLayers](lean/MathProofs/Erdos151/RamseyLayers.lean) reduce the sharper targets to maximal triangle-free graphs with degree constraints. [RamseySearch](lean/MathProofs/Erdos151/RamseySearch.lean) reindexes the nonneighbors Q of a chosen root on `Fin q` and its d neighbors on `Fin d`. The input X specifies the neighborhoods in Q. Each label L is the set of neighbors shared with the root. The Boolean test requires a simple triangle-free graph, disjoint labels across edges, common neighbors for missing edges, bounds on degrees, edge counts and label incidences, and the independent-set inequalities for every subset of Q. The parameter r bounds the order needed to find an independent set of size k − 1, forcing degree in Q at least q − r.

### Precise open cases

For every row below the missing theorem is that `layerTest k lo r eMin eMax X L = false` for **all** X and L of the indicated finite sizes. The numbers of edges refer to Q only. [RamseyCases](lean/MathProofs/Erdos151/RamseyCases.lean) proves sufficiency of these exclusions. It does not establish the exclusions.

| Requested bound | k | lo | r | q | d | eMin | eMax |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| R(3,8) ≤ 28 | 7 | 5 | 18 | 22 | 5 | 57 | 62 |
| R(3,8) ≤ 28 | 7 | 6 | 18 | 21 | 6 | 49 | 56 |
| R(3,8) ≤ 28 | 7 | 7 | 18 | 20 | 7 | 49 | 49 |
| R(3,10) ≤ 41 | 9 | 6 | 30 | 34 | 6 | 117 | 130 |
| R(3,10) ≤ 41 | 9 | 6 | 30 | 33 | 7 | 107 | 121 |
| R(3,10) ≤ 41 | 9 | 6 | 30 | 32 | 8 | 96 | 112 |

The last three rows form `Cases41 30` and suffice by themselves for `bound_of_cases`. Alternatively, proving the first three (`Cases28`) would allow r = 28 in the last three. The theorem `ramsey_data_of_cases` takes exactly that combination. The published bounds [McKay and Zhang](https://users.cecs.anu.edu.au/~bdm/papers/McKayRamsey_R38.pdf) and [Angeltveit](https://arxiv.org/abs/2401.00392) suffice mathematically. The [SAT and computer algebra work](https://www.ijcai.org/proceedings/2025/0292.pdf#page=7) discusses steps remaining in certification. None of those computations has been imported as a proof.

### Certificates and coverage

[RamseyLabels](lean/MathProofs/Erdos151/RamseyLabels.lean) proves necessary conditions for any extension in every numbering of Q. A pair of nonadjacent vertices without a common neighbor in Q must share a mark. For a repeated vertex this means it needs some mark. An edge between endpoints forces different marks on two such demands. An independent eight-set must see all but at most one mark. [RamseyCertificate](lean/MathProofs/Erdos151/RamseyCertificate.lean) names the marks by d pairwise conflicting demands. It tries every assignment for a further demand or every way for one of two distinct marks to hit an independent eight-set. Each branch must close by a conflict. The induction proving soundness and the concrete checks use ordinary kernel reduction.

Inputs are adjacency masks, least significant bit first, in the order of the [House of Graphs data](https://houseofgraphs.org/meta-directory/minimal-ramsey). The graph6 files are data sources only. A graph6 record gives its order followed by the bits for pairs (i,j) in increasing j and then increasing i < j. The mirrored Lean modules contain the decoded masks and witnesses. Neither the importer nor any claim of completeness of the data is needed to check the certificates.

| Vertices | Source file and SHA-256 | Concrete checks |
| ---: | --- | --- |
| 34 | [34, 129 edges](https://houseofgraphs.org/data/ramsey/minramsey/Ramseygraphs_3_9_34_e129_some.g6) `163a436ca724f85ce5d77c5db9db7dc970cf6ad0cdea3c3ecdb9ed3e90c3a887` | [14](lean/MathProofs/Erdos151/Ramsey34.lean) including 13 one-edge additions |
| 33 | [33, 118 edges](https://houseofgraphs.org/data/ramsey/minramsey/Ramseygraphs_3_9_33_e118_some.g6) `683a5b0b0f3e7757bef1a76d874a81d53f53a949f915d19fdfac27d98accc0ab` | [5](lean/MathProofs/Erdos151/Ramsey33.lean) |
| 32 | [32, 104 edges](https://houseofgraphs.org/data/ramsey/minramsey/Ramseygraphs_3_9_32_e104.g6) `feb5bd789012d9657246d235d3181db3bf607933085bf462ce05cd9703d15eef` | [39](lean/MathProofs/Erdos151/Ramsey32.lean) |

Counts refer to labeled inputs. [RamseyCover](lean/MathProofs/Erdos151/RamseyCover.lean) counts 258 ordered edges in the base on 34 vertices. In a residual with at most 260 ordered edges, a strict enlargement must add one reversed pair of arcs. The triangle condition restricts the added edge to the 13 checked positions. Thus `reject34` works whenever Q contains a spanning copy of the base, without any hypothesis about the labels. Six of the 13 additions use the eight-set step. As a cross-check, I separately decoded each graph6 record, compared every mask, recomputed the candidate additions and replayed the demands from the Lean files using sets of integers. All 58 searches closed. The longest certificate has 22 steps on 32 vertices.

### Smaller sufficient obligations

[RamseyRemaining](lean/MathProofs/Erdos151/RamseyRemaining.lean) and [RamseyPriority](lean/MathProofs/Erdos151/RamseyPriority.lean) give a second route, `bound_from_remaining`. It needs the following six fields of `Remaining41`. **All six are open.**

1. `Census34` requires every inclusion-minimal member of `ResidualGraph 117 130` on 34 vertices to contain a spanning copy of the 129-edge base. The predicate requires a simple triangle-free graph, independence number at most eight and the indicated inclusive edge bounds. Minimality is with respect to pointwise row inclusion within this family. Lean passes to such a minimal member and lifts containment back to the original residual. [RamseyCritical](lean/MathProofs/Erdos151/RamseyCritical.lean) proves an equivalent filter in `census_by_witnesses`. Every edge must be the only edge on some nine vertices. This holds even at 117 edges because the edge table applies again after a deletion if the independence cap survives.
2. The five tests below use k = 9, r = 30. Each requires rejection for every label assignment on the remaining residual graphs. The graphs must satisfy `ResidualGraph` for the specified range, be absent from the corresponding checked list up to isomorphism, and satisfy `ColorableNeeds`. This last filter asks for a d-coloring of the demands with distinct colors at conflicts and equal colors on demands sharing a degree-eight vertex, where there is room for just one mark.

| Field | q | d | Degree floor in the extension | Edges in Q |
| --- | ---: | ---: | ---: | ---: |
| `seven` | 33 | 7 | 7 | 107–121 |
| `eight` | 32 | 8 | 8 | 96–112 |
| `fromSixToSeven` | 33 | 7 | 6 | 121 |
| `fromSixToEight` | 32 | 8 | 6 | 112 |
| `fromSevenToEight` | 32 | 8 | 7 | 108–112 |

To justify the exceptions, start at minimum degree d. Write M for the sum of all degrees, B for the sum over the neighbors of the root and M′ = M − 2B. If every degree-d vertex violates M′ ≤ 369 − 18d, each sees more than half the total deficit from degree nine. Adjacent vertices have disjoint neighborhoods. Moving to a deficient neighbor of degree b then satisfies the inequality and b > d. For d = 6 the violation forces M′ ≥ 262 and B ≥ 50, hence M ≥ 362. For d = 7 all neighbors have degree at least eight, giving M ≥ 244 + 2·56 = 356. The new neighbor sum is at most 9b − (9 − d), giving the last three ranges. This avoids assuming that the root chosen for a small residual always has minimum degree.

For scale, [Angeltveit, §3.3](https://arxiv.org/pdf/2401.00392#page=3) reports 1,554,928,360 graphs on 32 vertices with at most 112 edges, 14,395 on 33 with at most 121, and five on 34 with at most 130. These are published census sizes before the additional filters above. The 58 Lean inputs can repeat isomorphism classes, so subtracting them from these counts would give a misleading measure of the work remaining. The kernel checks use no claim of completeness from this enumeration.

### Smaller targets for orders 65 and 66

[RamseyDensity](lean/MathProofs/Erdos151/RamseyDensity.lean) only needs sparse graph exclusions, with no label search. Each `NoSparse q a b` asserts that no `ResidualGraph a b` exists at order q. Both statements below are conditional. Either required exclusion follows from `Census34`, since 129 edges cannot fit in the stated ranges.

| Target | Sufficient missing statement | Consequence |
| --- | --- | --- |
| `bound_66_sparse` | `NoSparse 34 117 117` | R(3,10) ≤ 44 |
| `bound_65_sparse` | `NoSparse 34 117 122` | R(3,10) ≤ 43 |

At order 44 the lower bound of 198 edges forces regular degree nine. Deleting a closed neighborhood leaves exactly 117 edges on 34 vertices. At order 43 the chosen root leaves 34, 35 or 36 vertices, with at most 121, 130 or 139 edges respectively. For 36 vertices the existing lower bound is 140. If all 34-vertex candidates have at least 123 edges, then any 35-vertex candidate has at least 131. Indeed the edge table already gives at least 128 edges on 35 vertices, so some vertex has degree eight. Delete it and use the 34-vertex bound.

### Why one input suffices

[Star](lean/MathProofs/Erdos151/Star.lean) now states the obstruction in terms of the number of deleted vertices. The mixed-link contradiction forces a legal pair costing at most 15 with a retained core neighbor, or a legal triple costing at most 22. The argument applies at every order. For any r ≥ 41 with R(3,10) ≤ r, an order of at least r + 22 leaves at least r + 7 for the pair and r for the triple. For a colorable residual these are enough by the protected-vertex test and the direct Ramsey bound respectively.

For a noncolorable residual of size at least 41, missing a free ten would cap degrees at nine. Two anchors and three common neighbors leave at least 30 for eight. At size at least 48, missing a free eleven caps degrees at ten. Apply `Core.high` inside the residual. Four common neighbors leave at least 36 for nine, with a retained vertex of degree at most nine and lone degree at most two. Both cases close using R(3,8) ≤ 30. Substituting r = 45 proves the unconditional range from 67, and r = 41 gives the conditional range from 63.

## Previous reduction at 2389602ad

The [previous theorem](lean/MathProofs/Erdos151/Reduction.lean) `conditional_bound` is preserved for comparison. Its `supply` returned `Inputs`, including nine transfer fields and three construction fields. The first formalization took a shorter route. No proof of the full original `Inputs` structure is claimed.

* [Core](lean/MathProofs/Erdos151/Core.lean) proves minimum active degree eight and minimum core codegree two by coloring an omitted star or edge. [Mean](lean/MathProofs/Erdos151/Mean.lean) proves the triangle count by a rational linear map and the [sign argument used in Palomar](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/BikovAndSeymour.lean). Independent pairs outside the opposite neighborhood give [two legal anchors](lean/MathProofs/Erdos151/Anchors.lean).
* [Residual](lean/MathProofs/Erdos151/Residual.lean) and [Uncolored](lean/MathProofs/Erdos151/Uncolored.lean) discharge the graph transfers at 34, 35, 41, 48 and 49 with the two Ramsey inputs. `short_route_free` needs no transfers at 56 or 57. The uncolorable branch at those sizes is proved separately. The old interface’s general `cut56` and `active57` claims remain unproved and are unnecessary for `reduced_bound`.
* [WheelMatch](lean/MathProofs/Erdos151/WheelMatch.lean) proves Hall’s inequality for the triangles outside an induced wheel. [WheelPaint](lean/MathProofs/Erdos151/WheelPaint.lean) extends alternating spoke colors and excludes an all-codegree-three core. Together with the mean this forces an edge with at least four common neighbors. The two anchors leave a protected 48-set at every order from 64.
* At 63 the [star deletion](lean/MathProofs/Erdos151/Star.lean) and [overlap exclusion](lean/MathProofs/Erdos151/Zone.lean) implement the relevant arguments of the [original mixed proof](research/erdos151-order63-complete/MIXED_FINISH.md). [Incidence](lean/MathProofs/Erdos151/Incidence.lean) and [HighMarks](lean/MathProofs/Erdos151/HighMarks.lean) replace the finite census with counts in an arbitrary link. [Balance](lean/MathProofs/Erdos151/Balance.lean) derives all three local restrictions needed by [Mixed](lean/MathProofs/Erdos151/Mixed.lean). Thus `plan_sixtythree` and `plan_sixtyfour` require no numerical Ramsey arguments and no link hypotheses.

The detailed [proof map](lean/docs/erdos151-h13.md) gives the module dependencies. The [paper](preprints/erdos151-h13/paper.pdf) gives the counting argument and the exact short routes. All the formal results above are about actual graphs, including the construction of the transversal as a finite set.

## Independent checks

I tested the Boolean extension predicate separately in Lean. The rooted five-cycle passed. Merging its two distinct marks, deleting the edge in Q or demanding two edges each made the test fail as expected. These small examples check the implementation only. To repeat them, use the same Lean path as the audit below.

```lean
import MathProofs.Erdos151.Main
open Erdos151
def cycleEdges (i : Fin 2) : Finset (Fin 2) := {1 - i}
def cycleMarks (i : Fin 2) : Finset (Fin 2) := {i}
example : layerTest 2 2 1 1 1 cycleEdges cycleMarks = true := by decide +kernel
example : layerTest 2 2 1 1 1 cycleEdges (fun _ => ({0} : Finset (Fin 2))) = false := by decide +kernel
example : layerTest 2 2 1 1 1 (fun _ : Fin 2 => ∅) cycleMarks = false := by decide +kernel
example : layerTest 2 2 1 2 2 cycleEdges cycleMarks = false := by decide +kernel
```

### Earlier dossier checks

The [two independent checkers and coverage arguments](preprints/erdos151-h13/checks/README.md) use only the Python standard library. No incoming checker, fetched script or hook was run. Lean does not import these outputs.

| Check | Result |
| --- | --- |
| Mixed links at 8, 9 and 10 | 71, 305 and 1,853 generated. The filters retain 44, 122 and 392. Exactly two links have negative deficit. |
| High-edge matchings | 10 balanced marked objects, 2,400 ordered bijections, 64 survivors and one link type. Both pairing conclusions held. |
| Locally Wagner | 4,510 rooted covers. Propagation rejects 4,505 and the outer layer rejects two. The remaining three saturated graphs have orders 17, 17 and 21. All three explicit colorings pass on every triangle. |
| Double-cone square | 1,361 covers. Of these, 1,342 give an immediate witness, 18 are inconsistent and one yields a witness after propagation. |

These results belong to the independent verification of the research dossier at the predecessor revision. The diagram reference has been updated to page 9. No computation from these programs is needed for the new graph proofs. The support-size and density estimates used in the original arguments are also unnecessary.

## Fresh Lean verification

The toolchain on nibbles was the repository pin Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). All nine dependency revisions matched the manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The runs used an exclusive lock on `/tmp/math-lean-build.lock`, checked free space before compilation and used fresh output directories with no prebuilt project modules.

The incoming `Residual48.lean` used the deprecated `Symmetric` name and an unavailable `Irreflexive` name. The only change to a Lean file in the dossier spells out the same predicates under binders and updates the corresponding checksum. All 49 checksum entries across the seven manifests of the corrected band, H13 remaining, order-63 complete and order-64 complete directories matched after that change.

From 14:06:16 to 14:06:47 UTC on 15 December 2026, all 30 dossier files compiled with warnings treated as errors. The 202 named queries cover 134 theorems and 68 definitions. The transitive audit counted 482 declaration occurrences, including generated names, with zero nonstandard axioms. These are per-file totals across separate builds. Duplicate copies of Boundary and Amortization are included. There are 28 distinct file contents. The supporting files for smaller orders are included in this build audit only.

Of the 202 named dossier declarations, 39 use no axioms, nine use only `propext`, 72 use `propext` and `Quot.sound`, and 82 use those two plus `Classical.choice`. Across the 482 occurrences, the corresponding counts are 176, 20, 154 and 132. A new scan of all 30 dossier files and 40 library files found no occurrences of `sorry`, `admit`, `native_decide` or an `axiom` declaration.

The fresh library build and kernel replay ran from 20:05:13 to 20:08:08 UTC on 2026-12-15. Free space stayed above 471 GB. Lean compiled all 40 family modules with warnings treated as errors. I inspected the theorem parameters, printed axiom dependencies for every named declaration, ran `Lean.collectAxioms` over the complete module tables and replayed each module separately with `leanchecker`. The input checksums before compilation and after replay matched. This covers the PR family and its dependencies. Unrelated modules in the umbrella are outside the audit.

| Module | Named declarations | Including generated entries |
| --- | ---: | ---: |
| Graph | 15 | 19 |
| Colors | 14 | 35 |
| Mixed | 11 | 25 |
| Reduction | 17 | 64 |
| Links | 10 | 24 |
| Core | 18 | 25 |
| Residual | 16 | 34 |
| Mean | 16 | 36 |
| Anchors | 8 | 20 |
| Uncolored | 5 | 13 |
| Later | 11 | 21 |
| Small | 5 | 15 |
| Wheel | 9 | 34 |
| WheelCut | 16 | 35 |
| WheelMatch | 6 | 14 |
| WheelPaint | 9 | 19 |
| Star | 17 | 48 |
| Zone | 13 | 35 |
| Incidence | 9 | 31 |
| HighMarks | 5 | 14 |
| Balance | 7 | 30 |
| RamseyRoot | 18 | 52 |
| RamseyCount | 15 | 49 |
| RamseyLayers | 10 | 22 |
| RamseySix | 7 | 24 |
| RamseyEdges | 17 | 43 |
| RamseySearch | 5 | 10 |
| RamseyCases | 5 | 39 |
| Transfer | 6 | 18 |
| RamseyLabels | 9 | 21 |
| RamseyCertificate | 13 | 71 |
| Ramsey34 | 5 | 9 |
| Ramsey33 | 2 | 4 |
| Ramsey32 | 2 | 4 |
| RamseyCover | 12 | 36 |
| RamseyCritical | 3 | 6 |
| RamseyRemaining | 8 | 11 |
| RamseyPriority | 8 | 46 |
| RamseyDensity | 8 | 32 |
| Main | 12 | 34 |
| **Total** | **402** | **1122** |

The named declarations comprise 293 theorems, 91 definitions, 15 structures and 3 inductive types. The 1122 module entries represent 1121 distinct names. Independent modules can emit the same equation lemma, so the table counts repeated occurrences separately. The audit found **zero nonstandard axioms**. Each of `bound_from_67`, `bound_from_41`, `bound_of_cases`, `bound_from_remaining` and `reduced_bound` depends on exactly `propext`, `Classical.choice` and `Quot.sound`. Only the first of these five has no extra Ramsey or extension hypothesis.

| Transitive axiom set | Named | Module entries | Distinct names |
| --- | ---: | ---: | ---: |
| None | 12 | 65 | 65 |
| `propext` | 12 | 54 | 54 |
| `Quot.sound`, `propext` | 1 | 64 | 64 |
| `Classical.choice`, `Quot.sound`, `propext` | 377 | 939 | 938 |

## Paper

The [paper](preprints/erdos151-h13/paper.pdf) presents the conditional reduction. Its [source and reproduction instructions](preprints/erdos151-h13/README.md) are in the same directory. Two empty build directories received only the manuscript and renderer. Both PDFs matched each other and the mirrored file byte for byte. The first eleven A4 page bodies match their previous renderings pixel for pixel. I inspected pages 12 and 13, including the residual table, new certificate argument and relocated references. All fonts are embedded.

| File | SHA-256 |
| --- | --- |
| `paper.pdf` (13 pages, 141,378 bytes) | `0d076f331974d8e716e5a1281be24736c929631d841516d08b7cc7a4f2548626` |
| `paper.md` | `56b843ea5ebe524c7ca89af6f025d8297ebee80729c5c16e996f3ecc27ba16a4` |
| `render.py` | `10161309983d76057d26245eed5a832d05534d30a46d7d6034a0774918168d03` |

## Reproducing the Lean audit

Use `lean/` at the verified revision. Set `DEPS` to a directory with an identical manifest, toolchain and already built dependency packages, and `WORK` to a writable scratch directory. The following uses the existing nibbles lock. Only dependency libraries and the new outputs are on the project search path. There is no invocation of the repository Lake file.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
exec 9</tmp/math-lean-build.lock
flock -x 9
guard_space() {
  for volume in "$PWD" "$WORK"; do
    test "$(df -B1 --output=avail "$volume" | tail -1)" -ge 107374182400
  done
}
guard_space
lean --version
cmp lean-toolchain "$DEPS/lean-toolchain"
cmp lake-manifest.json "$DEPS/lake-manifest.json"
python3 -IB - "$DEPS" <<'PY'
import json, pathlib, subprocess, sys
for package in json.loads(pathlib.Path('lake-manifest.json').read_text())['packages']:
    repo = pathlib.Path(sys.argv[1]) / '.lake/packages' / package['name']
    rev = subprocess.check_output(['git', '-C', repo, 'rev-parse', 'HEAD'], text=True)
    assert rev.strip() == package['rev']
PY
out=$(mktemp -d "$WORK/erdos151.XXXXXXXX")
family=MathProofs/Erdos151
mkdir -p "$out/$family"
export TMPDIR="$out" LEAN_PATH="$(lean --print-prefix)/lib/lean"
for pkg in mathlib batteries aesop Qq importGraph LeanSearchClient plausible proofwidgets; do
  LEAN_PATH="$LEAN_PATH:$DEPS/.lake/packages/$pkg/.lake/build/lib/lean"
done
LEAN_PATH="$LEAN_PATH:$out"
sha256sum "$family"/*.lean > "$out/sources"
if grep -Enw 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern' "$family"/*.lean; then exit 1; fi
for module in Graph Colors Mixed Reduction Links Core Residual Mean Anchors Uncolored Later Small Wheel WheelCut WheelMatch WheelPaint Star Zone Incidence HighMarks Balance RamseyRoot RamseyCount RamseyLayers RamseySix RamseyEdges RamseySearch RamseyCases Transfer RamseyLabels RamseyCertificate Ramsey34 Ramsey33 Ramsey32 RamseyCover RamseyCritical RamseyRemaining RamseyPriority RamseyDensity Main; do
  guard_space
  lean -j2 -DwarningAsError=true -R . -o "$out/$family/$module.olean" "$family/$module.lean"
done
{
  echo 'import MathProofs.Erdos151.Main'
  echo 'import Lean.CoreM'
  echo 'import Lean.Util.CollectAxioms'
  awk '/^(theorem|lemma|def|structure|inductive) / {print "#print axioms Erdos151." $2}' "$family"/*.lean
  cat <<'LEAN'
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut modules := 0
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.Erdos151).isPrefixOf mod then
      modules := modules + 1
      IO.println s!"{mod} {data.constNames.size}"
      for n in data.constNames do
        count := count + 1
        for ax in (← collectAxioms n) do
          unless std.contains ax do
            throwError "unexpected axiom {ax} in {n}"
  unless modules == 40 && count == 1122 do
    throwError "unexpected module or declaration count"
LEAN
} > "$out/Audit.lean"
guard_space
lean -j2 -DwarningAsError=true "$out/Audit.lean"
for module in Graph Colors Mixed Reduction Links Core Residual Mean Anchors Uncolored Later Small Wheel WheelCut WheelMatch WheelPaint Star Zone Incidence HighMarks Balance RamseyRoot RamseyCount RamseyLayers RamseySix RamseyEdges RamseySearch RamseyCases Transfer RamseyLabels RamseyCertificate Ramsey34 Ramsey33 Ramsey32 RamseyCover RamseyCritical RamseyRemaining RamseyPriority RamseyDensity Main; do
  guard_space
  LEAN_NUM_THREADS=1 taskset -c 12 leanchecker -v "MathProofs.Erdos151.$module"
done
sha256sum -c "$out/sources"
```

For the separate archival run, enumerate `research/erdos151-*/**/*.lean` recursively. Treat each containing directory as a separate module root with its own empty output and use the same pinned dependencies. Compile `Support30Scalars` before its companion `Audit`. Use the file stem for the module name, import that module in a fresh driver, print axioms for its theorems and definitions in their declared namespace and match the exact module name in the transitive audit. Separate roots avoid collisions between repeated names such as `Counts`.
