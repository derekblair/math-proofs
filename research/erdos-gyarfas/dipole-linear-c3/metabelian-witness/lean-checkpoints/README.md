# Lean checkpoints for the metabelian Schreier proof

These Lean 4.27.0 files use narrow Init imports and no external packages. Run `sh replay.sh /path/to/lean` (or omit the argument with Lean on PATH). Each source file was independently replayed from a fresh or exact isolated copy. No imported project theorem, new axiom, or `sorry` is needed.

| File | What Lean checks |
| --- | --- |
| TapeBranching.lean | Finite collision-tree and ranked certificate-DAG soundness produces a simple dyadic cycle in the actual adjacency relation; the chart/readout interface derives return and collision equations. |
| RowDerivation.lean | Soundness of explicit signed, additive row derivations; no axioms. |
| TapeDemo.lean | An exact finite test exercising a genuine repeated-vertex branch of the checker. |
| ImageNineChart.lean | A literal 16-edge size-nine displacement profile: exact affine return and all collision dispositions. The graph theorem assumes local edge transport and the affine/properness interpretation of its rows, rather than assuming the cycle or the collision ledger. |
| AffineNineDemo.lean | Three actual finite two-row affine slit graphs over F₃², with a checked simple 8-cycle in each. This finite fixture is not the arbitrary-ambient size-nine theorem. |
| AffineInit.lean | Exact return of the 32-edge order-two tape is x+b+Tb+T²b if T³=I. Only the second offset's norm must vanish for closure; bridge legality and affine inverses are also checked. This module makes no simplicity claim. |
| ReachableSquareTerm.lean | An additive involution T is the identity when the square of its affine map is transitive by forward/backward steps. The theorem does not assume finite order or odd cardinality and uses no axioms. |

| ReachableSquare.lean | Even-power derived-orbit containment and the full algebraic implication: global signed comparisons plus derived transitivity force the common affine linear part to be the identity, without order or parity hypotheses. No axioms. |
| PointwiseAffine.lean | Uniformizes the two pointwise affine disjunctions and uses the signed derived-transitivity theorem; the upstream geometric comparison is still a hypothesis. |
| ThetaSubstitution.lean | Equal-length dyadic-arm substitution preserves actual cyclic adjacency, simplicity, and exact length. |
| ThetaLift.lean | Expands a genuine dyadic cycle of routed arm traversals to a simple cycle of length `2^(k+ℓ)`. Cross-arm disjointness follows from distinct typed fiber labels and injection at each slot, not from assuming expanded simplicity. The chart remains an input. |
| FiniteShoreDescent.lean | Arithmetic strict decrease of contracted shore size, finite chain bound, and well-founded lifting through a local transfer; no axioms. |
| DisplacementHulls.lean | For every add/neg-closed subset, containing the displacement image of T is equivalent to containing both displacement images of T² and T³. No axioms. |

The generic graph/certificate soundness theorem and the finite atlas still need to be assembled; the earlier symbolic landmark is only one fully interpreted profile. The group-to-fiber coordinate reduction, the other marked quotient proofs, construction of the Schreier arm charts, normal 2-subgroup extension and final theorem are not proved in Lean by these files. Graph results here use only Lean's printed standard axioms when listed.

[Written theorem and proof map](../THEOREM-METABELIAN-SCHREIER.md).

## Additional slit construction

Run `sh replay-slits-4.33.1.sh /path/to/lean` with Lean 4.33.1. This independent stdin replay builds both physical slit embeddings, explicit simple 4/8/16-cycles when the commuting comparisons fail uniformly, and the composed implication: no such cycle, commuting comparisons, a shared linear map and derived transitivity on the false row force the linear map to be the identity. The endpoint here assumes the two-row affine input. `TranslationClosure.lean` then completes this entire commuting branch: fixed-free repeated marks, both commuting comparisons, and derived transitivity on one row force an actual simple cycle of length 4, 8, or 16. It needs neither finite nor odd fibers. It also passed the pinned Lean 4.27.0 module replay and is included in the main replay. The separate stdin script was independently checked on both versions. The composed endpoint uses only `propext` and `Quot.sound`.

## Labelled quotient lift

`MarkedDyadicLaps.lean` constructs a simple actual labelled cycle from a dyadic quotient cycle and an injective return map with an exact dyadic first return. It derives vertex distinctness across laps, checks every adjacency including the seam, and excludes a one-lap quotient digon when its labels are distinct and the upstairs labelled edges are proper. `DyadicPeriods.lean` eliminates the exact-first-return premise: from any given dyadic return the least positive return divides it and is therefore dyadic. The composed graph lemma continues to assume prefix transport and at least one dyadic return; existence of a suitable return for a normal 2-subgroup action is still a separate group-theoretic step. Standard Lean axioms only.

`AffineAveraging.lean` separately produces an exact dyadic first return of an affine map from any positive seed return, by averaging the orbit under the dyadic power. Its explicit algebra interface includes an inverse for every odd scalar. That interface is not yet derived for concrete normal 2-fibers in Lean; the proof does not replace the written nonabelian central-orbit argument.

## Concrete group bridges (Mathlib)

The exact optional replay is `sh replay-mathlib.sh /path/to/mathlib4`, with Lean 4.27.0 and Mathlib v4.27.0 (commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`). It does not install dependencies. A prepared checkout needs the artifacts for `Mathlib.GroupTheory.QuotientGroup.Basic`, `Mathlib.GroupTheory.Commutator.Basic`, `Mathlib.GroupTheory.PGroup`, `Mathlib.Tactic.Group`, `Mathlib.Logic.Equiv.Sum`, and `Mathlib.SetTheory.Cardinal.Finite`.

- `SchreierFiber.lean` gives the actual right-coset fiber equivalence with no normality of the stabilizer, the shore cardinal product, transitivity of the normal subgroup along each fiber, exact chart transport under labeled multiplication, commuting linear parts for a metabelian group, and the actual common-linear/identity-bridge two-row gauge under its marked quotient hypotheses.
- `AffineTwoGroup.lean` derives invertible odd multiplication in a concrete finite abelian 2-group and finds an actual dyadic first return for any affine permutation.
- `AbelianTransitiveAction.lean` derives those affine coordinates from a faithful transitive finite abelian 2-group action and a permutation normalizing it through a given automorphism, then transports the dyadic period back to the actual permutation.

The Mathlib replay kernel-checked all three, with only the printed standard axioms. The formal assembly of the full marked quotient atlas and the final metabelian graph theorem are not covered here.

## Base one and the nine-image arithmetic layer

- `BaseOneDerivedAction.lean` kernel-checks the exact derived subgroup of a pair of affine permutations with commuting linear parts: it consists precisely of translations by the additive span of the mixed orbit of the primitive commutator displacement. It checks the coefficient-ring evaluation, unit relation, and three nonunit differences under the explicit faithful commutative coefficient-ring interface. The actual coefficient-ring construction, maximal ideals and joint CRT surjectivity are not claimed by this module.
- The [nine-image kernel arithmetic](image-nine-kernel/README.md) independently derives exact multiplication-by-power-of-two witnesses and checks all 48,956 integer identities plus 10,097 direct nonzero image assertions in Lean. It includes a concrete odd-fiber semantic soundness lemma. It is not an end-to-end checker for the symbolic graph trace, chart normalization, or the atlas DAG.

## From group actions to actual labelled quotient lifts

The pinned Mathlib replay now checks the nonabelian finite transitive 2-group normalizer theorem by central-orbit strict descent, then constructs the actual right-coset quotient lift. `ActualRightCosetLift.lean` starts with a proper marked bipartite graph on right cosets with any subgroup as stabilizer, a normal 2-subgroup, and a proper labelled dyadic quotient tape; it produces a labelled simple dyadic cycle. This covers a labelled quotient digon, and requires neither an externally supplied fiber chart nor an already-known return period. It does not by itself prove the quotient has a cycle.

The same optional replay checks two additional algebraic bridges. `BaseOneCoefficient.lean` constructs the actual endomorphism subring, its faithful-and-bijective evaluation coordinate, and the joint normalized three-residue-field map that intertwines the actual two affine marks in an odd base-one fiber. The cycle tapes and lift for this branch are separate. `SignedSlitRows.lean` verifies actual forward/backward tape semantics, image-valued carry, transfer of the restricted image coordinates, and the three kinds of terminal contradiction used by the numerical atlas. An independent Python comparator matches the published signed suffix evaluator at all 647 active tapes and 15,106 same-site collision relations; Lean does not yet verify the connection for each individual atlas node. All Lean proofs in the optional cold replay use only the printed standard axioms.
