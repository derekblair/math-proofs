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

`Headline` itself is not proved here. What remains are three results from the literature,
cited inside the proofs above and not formalized here (`ACPP/Defs.lean`): Lemma 2.1 of
ACPP v2 (`KahnLinial`); the packing lemma of Kahn and Saks, for posets, as ACPP v2, (A.5)
applies it (`KSPacking`; [BFT95, Lemma 2.2] as printed is false for sequences, see the
docstring of `KSPacking`); and [BFT95, Thm 4.2] for Case B (`BFTCaseB`).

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

/-- The bound claimed by the headline is below the universal upper bound `δ(P) ≤ 1/2`
(`balance_le_half`). -/
theorem headline_bound_lt_half {D : ℕ} (hD : 4 ≤ D) : c0 + 1 / (12 * (F D : ℝ)) < 1 / 2 :=
  (margin_case_C hD).trans (by norm_num)

end PosetSharedMiddle
