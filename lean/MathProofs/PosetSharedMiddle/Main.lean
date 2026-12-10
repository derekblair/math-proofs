import MathProofs.PosetSharedMiddle.SharedMiddle
import MathProofs.PosetSharedMiddle.MarkedPath
import MathProofs.PosetSharedMiddle.FirstVertex
import MathProofs.PosetSharedMiddle.Margin
import MathProofs.PosetSharedMiddle.Balance
import MathProofs.PosetSharedMiddle.ACPP.Theorem13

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

`Headline` itself is not proved here, because `CitedInputs` and `ACPPLemma23` are not
formalized.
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

/-- The bound claimed by the headline is below the universal upper bound `δ(P) ≤ 1/2`
(`balance_le_half`). -/
theorem headline_bound_lt_half {D : ℕ} (hD : 4 ≤ D) : c0 + 1 / (12 * (F D : ℝ)) < 1 / 2 :=
  (margin_case_C hD).trans (by norm_num)

end PosetSharedMiddle
