import Mathproofs.Combinatorics.TernaryTokushige7SegsAll

/-!
# Tokushige's problem for k = 7: the residual profiles

`statement7_iff_residual`: Statement 7 is equivalent to `Residual7`, the same statement for the
centre sequences whose first three centres have one of the profiles listed in
`Tokushige7Walk.residual7` (2,444 profiles, `residual7_length`).

The proof combines

* `Tokushige7.statement7_iff_uncertified`: by symmetry and coalescing, Statement 7 is equivalent
  to the statement for the profiles in normal form that are not certified;
* `Tokushige7Walk.good_of_normalForm` with `Tokushige7Walk.allPrefixGood`: the kernel walk over
  all 379,559 normal-form profiles shows that every one of them is certified or listed in
  `residual7`.

The list was produced by a search (`nfcert.cpp`) that found no certificate for these profiles;
this file does not prove that they have none. It proves that they are all that is left.

`statement7_of_not_residual` is the unconditional form: Statement 7 holds for every centre
sequence unless one of the 18 images of its profile under the symmetries of
`TokushigeSymmetry` (translating `u₁` and `u₂`, possibly negating every centre) is in
`residual7`.
-/

namespace Tokushige7
open TernaryCover TernaryContingency TokushigeProblem TokushigeProduct TokushigeBlocks
open TokushigeSymmetry Tokushige7Walk

theorem sum9_eq_ofFn (n : Fin 9 → Nat) : sum9 n = (List.ofFn n).sum := by
  have e : List.ofFn n = [n 0, n 1, n 2, n 3, n 4, n 5, n 6, n 7, n 8] := rfl
  rw [e]
  simp only [List.sum_cons, List.sum_nil, sum9]
  omega

/-- The profile of the first three centres counts their `22` columns. -/
theorem sum9_profile (u : Fin 22 → Word) (hu : ∀ j, (u j).length = 22) :
    sum9 (profile (u 0) (u 1) (u 2)) = 22 := by
  have h := profile_total (u 0) (u 1) (u 2) (by rw [hu, hu]) (by rw [hu, hu])
  rw [hu] at h
  rw [sum9_eq_ofFn]
  exact h

/-- Statement 7 for the centre sequences whose first three centres have a residual profile. -/
def Residual7 : Prop :=
  ∀ u : Fin 22 → Word, (∀ j, (u j).length = 22) →
    (List.finRange 9).map (profile (u 0) (u 1) (u 2)) ∈ residual7 →
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1)

/-- **The exact remaining gap for k = 7**: the 2,444 residual profiles. -/
theorem statement7_iff_residual : Statement 7 ↔ Residual7 := by
  constructor
  · intro h u hu _
    exact h u hu
  · intro h
    rw [statement7_iff_uncertified]
    intro u hu hnf hnc
    rcases good_of_normalForm allPrefixGood _ (sum9_profile u hu) hnf with hc | hm
    · exact absurd hc hnc
    · exact h u hu hm

/-- **Statement 7 outside the residual orbits.** If no image of the profile of the first three
centres under the symmetries is a residual profile, a good word exists. -/
theorem statement7_of_not_residual (u : Fin 22 → Word) (hu : ∀ j, (u j).length = 22)
    (h : ∀ (d₁ d₂ : Digit) (s : Bool),
      (List.finRange 9).map (fun t => profile (u 0) (u 1) (u 2)
        (transType (negDigit d₁) (negDigit d₂) (if s then negType t else t))) ∉ residual7) :
    ∃ w : Word, w.length = 22 ∧ ∀ j : Fin 22, g3 22 (u j) w < 3 * (j.val + 1) := by
  obtain ⟨d₁, d₂, s, hnf⟩ := exists_normal_form (u 0) (u 1) (u 2)
  refine solvable_of_normalize d₁ d₂ s u hu ?_
  have hl := normalize_length d₁ d₂ s u hu
  have hp : profile (normalize d₁ d₂ s u 0) (normalize d₁ d₂ s u 1) (normalize d₁ d₂ s u 2) =
      fun t => profile (u 0) (u 1) (u 2)
        (transType (negDigit d₁) (negDigit d₂) (if s then negType t else t)) :=
    funext (profile_normalize d₁ d₂ s u)
  rcases good_of_normalForm allPrefixGood _ (sum9_profile _ hl) (hp ▸ hnf) with hc | hm
  · exact statement7_certified _ hl hc
  · rw [hp] at hm
    exact absurd hm (h d₁ d₂ s)

end Tokushige7

#print axioms Tokushige7.statement7_iff_residual
#print axioms Tokushige7.statement7_of_not_residual
