import MathProofs.PosetSharedMiddle.SharedMiddle
import MathProofs.PosetSharedMiddle.MarkedPath
import MathProofs.PosetSharedMiddle.FirstVertex
import MathProofs.PosetSharedMiddle.Margin
import MathProofs.PosetSharedMiddle.Balance
import MathProofs.PosetSharedMiddle.ACPP.Theorem13
import MathProofs.PosetSharedMiddle.ACPP.CaseA
import MathProofs.PosetSharedMiddle.ACPP.CaseC
import MathProofs.PosetSharedMiddle.ACPP.CaseDIneq
import MathProofs.PosetSharedMiddle.ACPP.CrossProduct
import MathProofs.PosetSharedMiddle.ACPP.CaseB
import MathProofs.PosetSharedMiddle.ACPP.Packing
import MathProofs.PosetSharedMiddle.ACPP.KahnLinial
import MathProofs.PosetSharedMiddle.ACPP.KahnSaks
import MathProofs.PosetSharedMiddle.ACPP.MinkowskiQuadratic
import MathProofs.PosetSharedMiddle.ACPP.Support
import MathProofs.PosetSharedMiddle.ACPP.Faces
import MathProofs.PosetSharedMiddle.ACPP.MixedVolume
import MathProofs.PosetSharedMiddle.ACPP.MixedVolumeRecursion
import MathProofs.PosetSharedMiddle.ACPP.Ridges
import MathProofs.PosetSharedMiddle.ACPP.Hyperbolic

/-!
# PR #318: what Lean proves

The statements are in `Statement.lean`.

* `components`: `SharedMiddleBound`, `MarkedPathBound`, `FirstVertexBound` and
  `MarginArithmetic` are proved, on top of PR #122's directional bound
  (`PosetFiber.choose_bound_for_rank_extensions`).
* `headline_of_acppParametric`: `ACPPParametric → Headline`. The headline follows from the
  four components and the parametric form of ACPP v2, §§2–4.
* `acppParametric_of_cited` (`ACPP/Theorem13.lean`):
  `CitedInputs → ACPPLemma23 → ACPPParametric`. The argument of ACPP v2, §§2–4 is formalized
  in `ACPP/`. What remains are four statements (`ACPP/Defs.lean`): the three results ACPP v2
  cites without proof (`CitedInputs`: Lemma 2.1 of Kahn–Linial, [BFT95, Thms 4.1, 4.2] for
  Cases A and B, and the [BFT95] inequalities (2.1)–(2.2) for Case D), and Lemma 2.3 for
  Case C (`ACPPLemma23`), which ACPP v2 proves in Appendix A by reproducing [BFT95, §6].
* `headline_of_cited`: `CitedInputs → ACPPLemma23 → Headline`.
* `headline_of_bft`: `KahnLinial → KSPacking → BFTCaseB → BFTCrossProduct → Headline`. Three
  of the four statements above are proved from results that their proofs in the literature
  cite: `ACPPLemma23` from Lemma 2.1 and the packing lemma of Kahn and Saks
  (`acppLemma23_of_packing`, `ACPP/CaseC.lean`, following ACPP v2, Appendix A and
  [BFT95, §6]); Case A of `BFTCasesAB` outright (`bftCaseA`, `ACPP/CaseA.lean`,
  [BFT95, Thm 4.1]); and `BFTCaseDIneq` from [BFT95, Thm 3.2] (`bftCaseDIneq_of_crossProduct`,
  `ACPP/CaseDIneq.lean`, [BFT95, §5]), of whose three inequalities (5.7) and (5.8) are proved
  outright (`bftIneq57`, `bftIneq58`) and only (5.5) uses Thm 3.2 (`bftIneq55`). The
  packed-sequence analysis of ACPP v2, Appendix A and [BFT95, §2] is in `ACPP/Packed.lean`
  and `ACPP/PackedMono.lean`.
* `headline_of_kahnLinial_packing_caseB`: `KahnLinial → KSPacking → BFTCaseB → Headline`.
  [BFT95, Thm 3.2] is proved (`bftCrossProduct`, `ACPP/CrossProduct.lean`), by BFT's proof:
  the Ahlswede–Daykin four functions theorem (Mathlib's `four_functions_theorem`) applied to
  the splits of a linear extension at `y`, with Fishburn's inequality [BFT95, Thm 3.4]
  (`fishburn`, `ACPP/Fishburn.lean`) and [BFT95, Lemma 3.5] (`posCount_ratio_mono`,
  `ACPP/Positions.lean`). So the Case D inequalities that ACPP v2 cites are proved with no
  hypothesis (`bftCaseDIneq`).
* `headline_of_kahnLinial_packing_logConcave`:
  `KahnLinial → KSPacking → KSLogConcave → Headline`. [BFT95, Thm 4.2] (Case B), whose
  printed proof is a sketch, is proved from the Kahn–Saks inequality
  (`bftCaseB_of_logConcave`, `ACPP/CaseB.lean`).
* `headline_of_kahnLinial_logConcave`: `KahnLinial → KSLogConcave → Headline`. The packing
  lemma of Kahn and Saks for posets is proved from the Kahn–Saks inequality
  (`ksPacking_of_logConcave`, `ACPP/Packing.lean`): [FT93, Lemma 2.3], the linear
  inequality (2.5) of [BFT95], is proved outright (`pairSeq_succ_le_add`, `ACPP/Lemma23.lean`),
  and the comparison of heights in [BFT95, Lemma 2.2], which is false as printed, is proved
  for sequences satisfying (2.5) and (2.6) from `i = 1` (`IsPacked.seqHeight_le_of_isLCSeq`,
  `ACPP/PackingSeq.lean`).
* `headline_of_logConcave`: `KSLogConcave → Headline`. Lemma 2.1 of ACPP v2 (Kahn–Linial) is
  proved from the Kahn–Saks inequality (`kahnLinial_of_logConcave`, `ACPP/KahnLinial.lean`),
  through a bound for log-concave sequences (`sum_le_one_sub_exp_mul`,
  `ACPP/KahnLinialSeq.lean`): with `A = P[f(x) < f(y)]` and `d = a₁/A`, log-concavity gives
  `b_i ≤ b₁(1 + d)^{i-1}` and `∑ i a_i ≤ A/d`, and `h(x) ≤ h(y)` then forces `A ≥ e⁻¹`.
* `headline_of_alexandrovFenchelStronglyIsomorphic`:
  `AlexandrovFenchelStronglyIsomorphic → Headline`. The Kahn–Saks inequality is proved from the
  Alexandrov–Fenchel inequality for two strongly isomorphic polytopes with nonempty interior
  (`ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`, `ACPP/KahnSaks.lean`), following the
  account of the proof of [KS84] in [vHYZ, §3.1]: the slices `t_y - t_x = c` of the order
  polytope are the Minkowski combinations `(1 - c) K + c L` of the slices at `0` and `1`
  (`orderSlice_minkowski`, `ACPP/OrderSlice.lean`), and their volume is a polynomial in `c`
  whose coefficients are the probabilities `P[f(y) - f(x) = k]` (`volume_orderSlice`,
  `ACPP/SliceVolume.lean`; with Minkowski's theorem this gives [vHYZ, Lemma 3.2], cf. [KS84,
  (2.14)]). The inequality is applied to the slices at `ε` and `1 - ε` for `0 < ε < 1`, which
  are polytopes with nonempty interior and strongly isomorphic (`ACPP/SlicePolytope.lean`, by
  the Krein–Milman theorem and [CP22, Lemma 6.18]), and the limit `ε → 0`
  (`ACPP/Subdivision.lean`) gives the Kahn–Saks inequality.
* `headline_of_alexandrovFenchel`: `AlexandrovFenchelTwoBodies → Headline`, since Minkowski's
  theorem on mixed volumes and the Alexandrov–Fenchel inequality, for two convex bodies, imply
  `AlexandrovFenchelStronglyIsomorphic` (`alexandrovFenchelStronglyIsomorphic_of_twoBodies`,
  `ACPP/StronglyIsomorphic.lean`).
* `headline_of_alexandrovFenchelStronglyIsomorphicInner`:
  `AlexandrovFenchelStronglyIsomorphicInner → Headline`. The inequalities
  `V_{i-1} V_{i+1} ≤ V_i²` of `AlexandrovFenchelStronglyIsomorphic` for `i = 1` and `i = n - 1`
  are proved for any two convex bodies with nonempty interior (`minkowskiQuadratic`,
  `minkowskiQuadratic_symm`, `ACPP/MinkowskiQuadratic.lean`): they are Minkowski's quadratic
  inequality with `M = K` and `M = L`, derived from the Brunn–Minkowski inequality as
  [CP22, Lemma 6.17] derives the case `n = 2`. The Brunn–Minkowski inequality for nonempty
  compact sets in `ℝⁿ` (`brunnMinkowski`, `ACPP/BrunnMinkowski.lean`, [Ball, Thm 5.2]; in the
  plane [CP22, Thm 6.16]) is proved by Ball's proof: the one-dimensional Brunn–Minkowski and
  Prékopa–Leindler inequalities (`brunnMinkowski_line`, `prekopaLeindler_line`,
  `ACPP/PrekopaLeindler.lean`), then induction on the dimension for the multiplicative form
  (`brunnMinkowski_mul`). So `AlexandrovFenchelStronglyIsomorphic` is equivalent to
  `AlexandrovFenchelStronglyIsomorphicInner`, its inequalities for `2 ≤ i ≤ n - 2` only
  (`alexandrovFenchelStronglyIsomorphic_of_inner`, `AlexandrovFenchelStronglyIsomorphic.inner`),
  which ask nothing for `n ≤ 3`.
* `headline_of_alexandrovFenchelMixedVolumeInner`:
  `AlexandrovFenchelMixedVolumeInner → Headline`. Minkowski's theorem for two polytopes
  ([CP22, Thm 6.1] with `r = 2`, for polytopes) is proved (`minkowski_volume_smul_add_smul`,
  `ACPP/MixedVolume.lean`): `vol(aK + bL) = ∑_{i=0}^{n} C(n, i) a^{n-i} b^i V_i` with
  `V_i ≥ 0`, by induction on the dimension through the decomposition of a polytope with `0` in
  its interior into the pyramids over its faces (`volume_eq_sum_volume_pyramid`,
  `volume_pyramid`, `ACPP/Pyramid.lean`, [CP22, proof of Lemma 6.7]; faces of polytopes in
  `ACPP/PolytopeFace.lean`; Cavalieri's principle in `ACPP/Cavalieri.lean`). Its coefficients
  are the mixed volumes `mixedVolume K L i = V(K[n - i], L[i])`, which the volumes determine
  (`mixedVolume_unique`), with `V(K, …, K) = vol(K)` (`mixedVolume_self`). So
  `AlexandrovFenchelStronglyIsomorphicInner` is equivalent to the Alexandrov–Fenchel inequality
  for these mixed volumes (`AlexandrovFenchelMixedVolumeInner`,
  `alexandrovFenchelStronglyIsomorphicInner_iff`).
* `headline_of_alexandrovFenchelMixedVolumeInnerLower`:
  `AlexandrovFenchelMixedVolumeInnerLower → Headline`. Mixed volumes are symmetric
  (`mixedVolume_symm`), so exchanging the polytopes and reflecting `i` derives the upper inner
  indices from the lower ones (`alexandrovFenchelMixedVolumeInner_of_lower`). The hypothesis has
  only `2 ≤ i` and `2i ≤ n`, a strictly smaller set of inequalities; the full inner hypothesis
  implies it (`AlexandrovFenchelMixedVolumeInner.lower`).
* `headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered`:
  `AlexandrovFenchelMixedVolumeInnerLowerCentered → Headline`. Mixed volumes and strong
  isomorphism are translation invariant (`mixedVolume_add_singleton`,
  `StronglyIsomorphic.add_singleton`), so the lower-half hypothesis follows from its restriction
  to polytopes with `0` in their interiors (`alexandrovFenchelMixedVolumeInnerLower_of_centered`).
  This is a strictly smaller class of geometric instances; the lower-half hypothesis implies it
  (`AlexandrovFenchelMixedVolumeInnerLower.centered`).
* `headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume`:
  `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume → Headline`. Mixed volumes are homogeneous:
  `V(rK[n - i], sL[i]) = r^{n-i} s^i V(K[n - i], L[i])` (`mixedVolume_smul`), and scaling
  preserves polytopes, interiors and strong isomorphism. So the centered lower-half hypothesis is
  equivalent to its restriction to polytopes of volume one
  (`alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume`). This is a strictly smaller
  class of geometric instances; the centered hypothesis implies it
  (`AlexandrovFenchelMixedVolumeInnerLowerCentered.unitVolume`).

`Headline` itself is not proved here. What remains is classical convex geometry that the proof
of the Kahn–Saks inequality uses and that Mathlib does not have: the centered lower half of the
inner-index Alexandrov–Fenchel inequality for the mixed volumes of two strongly isomorphic
polytopes, now for polytopes of volume one (`AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`,
`ACPP/MixedVolume.lean`, [CP22, Thm 6.2]). The earlier centered, lower-half and full inner
hypotheses remain sufficient. By [SvH19, §1], the derivation from the Brunn–Minkowski inequality
"only yields special cases" of the Alexandrov–Fenchel inequality in higher dimension.

`ACPP/Hyperbolic.lean` proves the algebraic engine of the proof of the inequality in [CP22, §3,
§6.4–6.5], which is not yet applied to mixed volumes: hyperbolic matrices, with the three
equivalent conditions of [CP22, Lem 3.5] and [SvH19, Lem 2.9]
(`isHyperbolic_iff_complement`, `isHyperbolic_iff_eigenvectors_parallel`); the induction step of
the local–global principle [CP22, Thm 3.4] for a vertex whose out-neighbors are sinks
(`isHyperbolic_of_inh_pull_irreducible`); and the two facts that [CP22] takes from the
Perron–Frobenius theorem (`eigenvalue_le_one_of_irreducible`,
`eq_smul_of_eigenvalue_one`). Feeding it needs the mixed volume matrices of [CP22, §6.3], their
inheritance and pullback properties and the irreducibility of the facet graph, none of which is
formalized. No theorem of that module is used on the route to `Headline`.

`ACPP/Support.lean`, `ACPP/Faces.lean`, `ACPP/MixedVolumeRecursion.lean` and `ACPP/Ridges.lean`
prove the part of [CP22, §6.2] that precedes the mixed volume matrix, likewise not applied to
the inequality: the support function; the faces of strongly isomorphic polytopes ([CP22,
Lemma 6.5]), their projections and the existence of facets; for two polytopes, the mixed volumes
through those of the facets ([CP22, Lemma 6.8], `mixedVolume_eq_sum_binomLift`) and their
positivity ([CP22, Lemma 6.3], `mixedVolume_pos_of_stronglyIsomorphic`); the support of a facet
toward a ridge ([CP22, Lemma 6.6]) and the two facets of a ridge (`exists_second_facet`,
`normalFace_eq_or_eq_of_subset_ridge`), which identify the ridges with the facets of the facets;
and the invariance of mixed volumes under a change of the linear identification of a subspace
(`mixedVolume_image`, `mixedVolume_comp_smul_volume`). No theorem of these modules is used on
the route to `Headline` either.

`Balance.lean` checks that the definitions behave as intended: `P[x ≺ y] + P[y ≺ x] = 1`,
`0 < δ(P) ≤ 1/2` for a non-chain, and `headline_bound_lt_half` shows that the claimed
bound is below `1/2`.
-/

namespace PosetSharedMiddle

/-- The four components of PR #318 that Lean proves. -/
theorem components :
    SharedMiddleBound ∧ MarkedPathBound ∧ FirstVertexBound ∧ MarginArithmetic :=
  ⟨sharedMiddleBound, markedPathBound, firstVertexBound, marginArithmetic⟩

/-- **Reduction of the headline.** Substituting `q = 1/F(D)`, `m = 1/(D+1)` and
`η = 1/(12 F(D))` into the parametric form of ACPP v2 gives PR #318's headline. -/
theorem headline_of_acppParametric (h : ACPPParametric) : Headline := by
  intro D hD α _ _ hnc hthin
  obtain ⟨h1, h2, h3⟩ := marginArithmetic D hD
  have hη : (0 : ℝ) < 1 / (12 * (F D : ℝ)) :=
    one_div_pos.mpr (mul_pos (by norm_num) (by exact_mod_cast F_pos D))
  exact h D (by omega) (1 / (F D : ℝ)) (1 / ((D : ℝ) + 1)) (1 / (12 * (F D : ℝ)))
    (sharedMiddleBound D) (firstVertexBound D) hη h1 h2 (h3 _ le_rfl) α hnc hthin

/-- **PR #318's headline from the results ACPP v2 cites and ACPP v2, Lemma 2.3.** -/
theorem headline_of_cited (h : CitedInputs) (h23 : ACPPLemma23) : Headline :=
  headline_of_acppParametric (acppParametric_of_cited h h23)

/-- `CitedInputs` from Lemma 2.1, [BFT95, Thm 4.2] (Case B; Case A is `bftCaseA`) and
[BFT95, Thm 3.2] (from which the Case D inequalities follow, [BFT95, §5]). -/
theorem citedInputs_of_bft (hKL : KahnLinial) (hB : BFTCaseB) (hX : BFTCrossProduct) :
    CitedInputs :=
  ⟨hKL, bftCasesAB_of_caseB hB, bftCaseDIneq_of_crossProduct hX⟩

/-- **PR #318's headline from four results from the literature**: Lemma 2.1 of ACPP v2
(Kahn–Linial), the packing lemma of Kahn and Saks for posets ([KS84]; [BFT95, Lems 2.1–2.2];
ACPP v2, (A.5)), [BFT95, Thm 4.2] and [BFT95, Thm 3.2]. -/
theorem headline_of_bft (hKL : KahnLinial) (hKS : KSPacking) (hB : BFTCaseB)
    (hX : BFTCrossProduct) : Headline :=
  headline_of_cited (citedInputs_of_bft hKL hB hX) (acppLemma23_of_packing hKL hKS)

/-- **ACPP v2, (2.1)–(2.2)**, the Case D inequalities that ACPP cites from [BFT95]: proved,
by [BFT95, §5] (`bftCaseDIneq_of_crossProduct`) and [BFT95, Thm 3.2] (`bftCrossProduct`). -/
theorem bftCaseDIneq : BFTCaseDIneq :=
  bftCaseDIneq_of_crossProduct bftCrossProduct

/-- **PR #318's headline from three results from the literature**: Lemma 2.1 of ACPP v2
(Kahn–Linial), the packing lemma of Kahn and Saks for posets ([KS84]; [BFT95, Lems 2.1–2.2];
ACPP v2, (A.5)) and [BFT95, Thm 4.2]. [BFT95, Thm 3.2] is proved (`bftCrossProduct`). -/
theorem headline_of_kahnLinial_packing_caseB (hKL : KahnLinial) (hKS : KSPacking)
    (hB : BFTCaseB) : Headline :=
  headline_of_bft hKL hKS hB bftCrossProduct

/-- **PR #318's headline from three results from the literature, with Case B proved**:
Lemma 2.1 of ACPP v2 (Kahn–Linial), the packing lemma of Kahn and Saks for posets, and the
Kahn–Saks inequality [FT93, Thm 2.4] (`KSLogConcave`). [BFT95, Thm 4.2] (Case B) is proved from
`KSLogConcave` (`bftCaseB_of_logConcave`, `ACPP/CaseB.lean`). -/
theorem headline_of_kahnLinial_packing_logConcave (hKL : KahnLinial) (hKS : KSPacking)
    (hLC : KSLogConcave) : Headline :=
  headline_of_kahnLinial_packing_caseB hKL hKS (bftCaseB_of_logConcave hLC)

/-- **PR #318's headline from two results from the literature**: Lemma 2.1 of ACPP v2
(Kahn–Linial, [KL91]) and the Kahn–Saks inequality ([KS84]; [FT93, Thm 2.4], `KSLogConcave`).
The packing lemma of Kahn and Saks for posets is proved from `KSLogConcave`
(`ksPacking_of_logConcave`, `ACPP/Packing.lean`), as is [BFT95, Thm 4.2]
(`bftCaseB_of_logConcave`, `ACPP/CaseB.lean`). -/
theorem headline_of_kahnLinial_logConcave (hKL : KahnLinial) (hLC : KSLogConcave) :
    Headline :=
  headline_of_kahnLinial_packing_logConcave hKL (ksPacking_of_logConcave hLC) hLC

/-- **PR #318's headline from one result from the literature**: the Kahn–Saks inequality
([KS84]; [FT93, Thm 2.4], `KSLogConcave`). Lemma 2.1 of ACPP v2 (Kahn–Linial, [KL91]) is
proved from it (`kahnLinial_of_logConcave`, `ACPP/KahnLinial.lean`), as are the packing lemma
of Kahn and Saks for posets and [BFT95, Thm 4.2]. -/
theorem headline_of_logConcave (hLC : KSLogConcave) : Headline :=
  headline_of_kahnLinial_logConcave (kahnLinial_of_logConcave hLC) hLC

/-- **PR #318's headline from the Alexandrov–Fenchel inequality for two strongly isomorphic
polytopes with nonempty interior** (`AlexandrovFenchelStronglyIsomorphic`, [CP22, Thm 6.2]).
The Kahn–Saks inequality is proved from it
(`ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`, `ACPP/KahnSaks.lean`), by the proof of
[KS84] as [vHYZ, §3.1] recalls it, applied to the slices of the order polytope at `ε` and
`1 - ε` and followed by the limit `ε → 0`. -/
theorem headline_of_alexandrovFenchelStronglyIsomorphic
    (hAF : AlexandrovFenchelStronglyIsomorphic) : Headline :=
  headline_of_logConcave (ksLogConcave_of_alexandrovFenchelStronglyIsomorphic hAF)

/-- **PR #318's headline from Minkowski's theorem on mixed volumes and the Alexandrov–Fenchel
inequality, for two convex bodies** (`AlexandrovFenchelTwoBodies`, [CP22, Thms 6.1, 6.2]),
which imply `AlexandrovFenchelStronglyIsomorphic`
(`alexandrovFenchelStronglyIsomorphic_of_twoBodies`). -/
theorem headline_of_alexandrovFenchel (hAF : AlexandrovFenchelTwoBodies) : Headline :=
  headline_of_alexandrovFenchelStronglyIsomorphic
    (alexandrovFenchelStronglyIsomorphic_of_twoBodies hAF)

/-- **PR #318's headline from the Alexandrov–Fenchel inequality for two strongly isomorphic
polytopes with nonempty interior, for the indices `2 ≤ i ≤ n - 2`**
(`AlexandrovFenchelStronglyIsomorphicInner`): the indices `i = 1` and `i = n - 1` are
Minkowski's quadratic inequality, proved from the Brunn–Minkowski inequality
(`alexandrovFenchelStronglyIsomorphic_of_inner`). -/
theorem headline_of_alexandrovFenchelStronglyIsomorphicInner
    (hAF : AlexandrovFenchelStronglyIsomorphicInner) : Headline :=
  headline_of_alexandrovFenchelStronglyIsomorphic
    (alexandrovFenchelStronglyIsomorphic_of_inner hAF)

/-- **PR #318's headline from the Alexandrov–Fenchel inequality for the mixed volumes of two
strongly isomorphic polytopes with nonempty interior, for the indices `2 ≤ i ≤ n - 2`**
(`AlexandrovFenchelMixedVolumeInner`, [CP22, Thm 6.2]): by Minkowski's theorem for two polytopes
(`minkowski_volume_smul_add_smul`) it is equivalent to `AlexandrovFenchelStronglyIsomorphicInner`
(`alexandrovFenchelStronglyIsomorphicInner_iff`). -/
theorem headline_of_alexandrovFenchelMixedVolumeInner (hAF : AlexandrovFenchelMixedVolumeInner) :
    Headline :=
  headline_of_alexandrovFenchelStronglyIsomorphicInner
    (alexandrovFenchelStronglyIsomorphicInner_iff.mpr hAF)

/-- **PR #318's headline from the lower half of the inner-index Alexandrov–Fenchel inequality**
(`AlexandrovFenchelMixedVolumeInnerLower`): the upper indices follow by symmetry
(`alexandrovFenchelMixedVolumeInner_of_lower`). -/
theorem headline_of_alexandrovFenchelMixedVolumeInnerLower
    (hAF : AlexandrovFenchelMixedVolumeInnerLower) : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInner
    (alexandrovFenchelMixedVolumeInner_of_lower hAF)

/-- **PR #318's headline from the centered lower half of the inner-index Alexandrov–Fenchel
inequality** (`AlexandrovFenchelMixedVolumeInnerLowerCentered`): mixed volumes and strong
isomorphism are translation invariant, so the general lower half follows from the case with `0`
in both interiors (`alexandrovFenchelMixedVolumeInnerLower_of_centered`). -/
theorem headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered
    (hAF : AlexandrovFenchelMixedVolumeInnerLowerCentered) : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInnerLower
    (alexandrovFenchelMixedVolumeInnerLower_of_centered hAF)

/-- **PR #318's headline from the centered lower half of the inner-index Alexandrov–Fenchel
inequality for polytopes of volume one** (`AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`):
by homogeneity of mixed volumes it is equivalent to `AlexandrovFenchelMixedVolumeInnerLowerCentered`
(`alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume`). -/
theorem headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume
    (hAF : AlexandrovFenchelMixedVolumeInnerLowerUnitVolume) : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered
    (alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume hAF)

/-- The bound claimed by the headline is below the universal upper bound `δ(P) ≤ 1/2`
(`balance_le_half`). -/
theorem headline_bound_lt_half {D : ℕ} (hD : 4 ≤ D) : c0 + 1 / (12 * (F D : ℝ)) < 1 / 2 :=
  (margin_case_C hD).trans (by norm_num)

end PosetSharedMiddle
