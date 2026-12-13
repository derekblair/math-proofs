import Mathlib

open scoped BigOperators
namespace URMSigned

/-- Sum of the three signed optional-tie weave recurrence terms. -/
theorem delannoyMass (D : ℕ → ℕ → ℤ)
    (hL : ∀ a, D a 0 = (-1) ^ a)
    (hR : ∀ b, D 0 b = (-1) ^ b)
    (hS : ∀ a b, D (a+1) (b+1) = -D a (b+1) - D (a+1) b - D a b) :
    ∀ a b, D a b = (-1) ^ (a+b) := by
  have claim (n : ℕ) : ∀ a b, a+b = n → D a b = (-1) ^ (a+b) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hn
      rcases a with _ | a <;> rcases b with _ | b
      · simpa using hL 0
      · simpa using hR (b+1)
      · simpa using hL (a+1)
      · rw [hS, ih _ (by omega) _ _ rfl, ih _ (by omega) _ _ rfl, ih _ (by omega) _ _ rfl]
        rw [show a + (b+1) = a+b+1 by omega, show a+1+b = a+b+1 by omega,
          show a+1+(b+1) = (a+b+1)+1 by omega]
        simp only [pow_succ]
        ring
  exact fun a b => claim (a+b) a b rfl

/-- Abstract signed peel cancellation. Each nonempty remaining set has a
nonempty set of simultaneously deletable labels. -/
theorem signedPeelMass {E : Type*} [DecidableEq E] (R : Finset E → Finset E) (F : Finset E → ℤ)
    (hsub : ∀ S, R S ⊆ S) (hne : ∀ S, S.Nonempty → (R S).Nonempty)
    (h0 : F ∅ = 1)
    (hS : ∀ S, S.Nonempty →
      F S = -(∑ T ∈ (R S).powerset.erase ∅, (-1 : ℤ) ^ T.card * F (S \ T))) :
    ∀ S, F S = 1 := by
  have claim (n : ℕ) : ∀ S : Finset E, S.card = n → F S = 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hn
      by_cases hs : S.Nonempty
      · rw [hS S hs]
        have replace : (∑ T ∈ (R S).powerset.erase ∅, (-1 : ℤ) ^ T.card * F (S \ T)) =
            (∑ T ∈ (R S).powerset.erase ∅, (-1 : ℤ) ^ T.card) := by
          apply Finset.sum_congr rfl
          intro T hT
          have hT' := Finset.mem_erase.mp hT
          have sub := (Finset.mem_powerset.mp hT'.2).trans (hsub S)
          have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT'.1)
          have hlt : (S \ T).card < n := by
            rw [← hn, Finset.card_sdiff_of_subset sub]
            have hle := Finset.card_le_card sub
            omega
          rw [ih _ hlt _ rfl, mul_one]
        rw [replace]
        have balance := Finset.sum_powerset_neg_one_pow_card_of_nonempty (hne S hs)
        have un := Finset.sum_erase_add
          (s := (R S).powerset) (a := (∅ : Finset E))
          (fun T : Finset E => (-1 : ℤ) ^ T.card) (Finset.empty_mem_powerset _)
        simp only [Finset.card_empty, pow_zero] at un
        omega
      · simpa [Finset.not_nonempty_iff_eq_empty.mp hs] using h0
  exact fun S => claim S.card S rfl

#print axioms delannoyMass
#print axioms signedPeelMass
end URMSigned
