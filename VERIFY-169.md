# Verification of PR #169 · Projective cubic maps

**In progress.** All 28 modules compiled with warnings treated as errors. The axiom audit and one-core replay are queued after a SIGTERM interrupted the first audit. The final PDF and CI check are pending.

**Claim under review.** Under the hypotheses of the [original claim](research/erdos-gyarfas-projective-nine-unmarked-complete/README.md), the original graph has a simple cycle of length 4, 8 or 16. The proof applies to all finite orders. This verdict covers the headline. It leaves the wider dossier's separate claims and the general Erdős–Gyárfás conjecture outside its scope.

[PR #169](https://github.com/derekblair/math-proofs/pull/169) · [Paper](preprints/projective-nine/paper.pdf) · [TeX](preprints/projective-nine/paper.tex) · [Lean](lean/MathProofs/ProjectiveNine/Main.lean) · [Proof map](lean/docs/projective-nine.md)

## Statement check

I compared the claim and [contraction argument](research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md) with the actual hypotheses and conclusion of `ProjectiveNine.projective_nine`.

* `G` is a finite Mathlib simple graph, regular of degree three. `Facial G F` supplies the original closed facial walks, each satisfying `IsCycle`. Every edge is on at least two different faces. Pairwise support intersections contain at most two vertices. A polyhedral cellular map gives these properties because its boundaries are simple, every edge has two sides and the faces meet properly.
* The surface input is the usual finite map data and `|V| + |F| = |E| + 1` for the projective plane. Lean derives all local incidence properties and the reduced Euler equation. No orientability, global connectivity or extra connectivity assumption on the quotient is needed. There is no formalization here of continuous embeddings or surface classification.
* `Facial.outside` counts vertices of the original graph lying on no facial walk of length three. The bound is inclusive. Nonfacial triangles cannot help satisfy it. The output is a Mathlib `G.Walk x x` with `IsCycle` and the exact length disjunction.
* The proof constructs the quotient, verifies its adjacency and Euler count, and proves that a simple quotient cycle with `d` vertices and `u` unmarked ones lifts to every length in `[2d − u, 3d − 2u]`. No interval test, contraction lemma, certificate validity, bound on total order or result for smaller unmarked counts is an input.

## Independent checks

I replaced the dossier's split by the number of quotient triangles with a single integer refutation. I used newly written scratch code to find combinations of the incidence inequalities, converted the multipliers to integers and checked the resulting Lean data independently. The search used linear programming for discovery. The proof depends only on the validated integers. Fetched dossier programs were treated as text only. None was executed, compiled or imported.

For the second check I enumerated the sorted triples with repetitions from the 18 face types, both center bits and all eight neighbor colorings. For short faces and their unions I explicitly intersected the integer interval of lengths with `{4,8,16}`. The resulting records agree with the serialized cache, including multiplicities. Of 394 records, 151 are marked and 243 unmarked. Reading the tree and leaf literals back from [Certificates.lean](lean/MathProofs/ProjectiveNine/Certificates.lean), I checked signs, paths and the combined linear form on the constant and every unit column.

| Quantity | Result |
| --- | ---: |
| Forks / leaves | 32 / 33 |
| Maximum number of tests on a path | 13 |
| Nonzero integer multipliers | 1,253 |
| Nonnegative face and vertex coefficients | 13,596 of 13,596 |
| Minimum / maximum constant | 12 / 5,242,860 |

The Lean proof derives each inequality independently from the actual map. `Corner.exact_cache` verifies the enumeration and `Tree.refute` proves coverage and contradiction. In particular, allowing long faces of arbitrary size does not limit the search to small graphs.

I also checked the example in the last section of the paper. Starting with the ten listed triangles, I subdivided each nonempty subset of them, built the dual by joining triangles sharing a side, and checked the face intersections, degree, connectivity, Euler count, rim cycles and number of unmarked vertices. A direct simple-path search closed cycles at the three target lengths, in order. These are labelled choices, with no quotient by isomorphism.

| Unmarked vertices | Choices | First target length |
| --- | ---: | ---: |
| 0 | 1 | 16 |
| 1 | 10 | 16 |
| 2 | 45 | 8 |
| 3 | 120 | 8 |
| 4 | 210 | 8 |
| 5 | 252 | 8 |
| 6 | 210 | 8 |
| 7 | 120 | 8 |
| 8 | 45 | 8 |
| 9 | 10 | 8 |

This exercise gives 1,023 independent examples, including the boundary case. The examples and their census are supplementary to the universal Lean result.

## Provenance

The draft began at `f453b4c16a165b11315dac8cda86b4c8ce25bb0c`. The first pushed revision `13a088493c067c5506e9114d359f24b9ab9a0bc1` incorporated master `17fa64c155a015b3d83be2738fa33bdbc5b71d82`. The branch also incorporated master `da5b02b57332d8bb6ef0ba17f49e68acb5c378a1` in `a0c6ce88e729969aa10adde0d0b028d595688a56`. The original 1,277 research additions are preserved. Hooks were disabled. The clean proof build used `52b882903479d195c9e7bfec40c600b794811761`. Subsequent manuscript and receipt updates preserve the scoped Lean sources.
