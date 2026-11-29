import LargeLightPair

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W]

theorem large_pair_saving_nat (l a d : ℕ) (ha : a ≤ l) (hl : 3 ≤ l)
    (hd : 1 ≤ d) (hfour : 4 ≤ l → 2 ≤ d) :
    (if l = 3 then 2 else l) ≤ (l-a)*d+a.choose 2 := by
  have h₁ := int_two_choose_two a
  have hsub : ((l-a : ℕ) : ℤ) = (l : ℤ)-(a : ℤ) := Nat.cast_sub ha
  by_cases h : l = 3
  · subst l
    simp only [if_pos rfl]
    have hh := Nat.mul_le_mul_left (3-a) hd
    rw [Nat.mul_one] at hh
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha' with rfl|rfl|rfl|rfl <;> norm_num at hh ⊢ <;> omega
  · rw [if_neg h]
    have h4 : 4 ≤ l := by omega
    have hd' := Nat.mul_le_mul_left (l-a) (hfour h4)
    have hsq : 0 ≤ ((a : ℤ)-2)*((a : ℤ)-3) := by
      by_cases hh : a ≤ 2
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hL : 6 ≤ 2*(l : ℤ) := by omega
    have ht : (l : ℤ) ≤ ((l-a : ℕ) : ℤ)*2+(a.choose 2 : ℤ) := by
      rw [hsub]
      nlinarith only [h₁,hsq,hL]
    have hn : l ≤ (l-a)*2+a.choose 2 := by exact_mod_cast ht
    omega

/-- A missing slot can be treated as nonlarge without losing the saving. -/
theorem light_budget_pad_arithmetic (q l t a : ℕ) (ht : t ≤ l) (hat : a ≤ t)
    (hl : 3 ≤ l) (hn : 7 ≤ q+l) :
    (2*t).choose 2 + a*(2*q+l-2) + (t-a)*(q+max 2 q) +
      (if l = 3 then 2 else l) ≤ l*(2*(q+l)-1+(l-2)) + a.choose 2 := by
  let c := 2*q+l-2
  let b := q+max 2 q
  let d := c-b
  have hbc : b ≤ c := by
    dsimp [b,c]
    by_cases h : 2 ≤ q
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega : q ≤ 2)]; omega
  have hd : 1 ≤ d := by
    dsimp [d,b,c]
    by_cases h : 2 ≤ q
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega : q ≤ 2)]; omega
  have hd' : 4 ≤ l → 2 ≤ d := by
    intro hl'
    dsimp [d,b,c]
    by_cases h : 2 ≤ q
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega : q ≤ 2)]; omega
  have ha := hat.trans ht
  have hs := large_pair_saving_nat l a d ha hl hd hd'
  have hchoose := Nat.choose_le_choose 2 (Nat.mul_le_mul_left 2 ht)
  have hcost := Nat.mul_le_mul_right b (show t-a ≤ l-a by omega)
  have hprod : a*c+(l-a)*b+(l-a)*d = l*c := by
    rw [Nat.add_assoc,← Nat.mul_add,show b+d=c by dsimp [d]; omega,
      ← Nat.add_mul,show a+(l-a)=l by omega]
  have hcore : (2*l).choose 2 + l*c = l*(2*(q+l)-1+(l-2)) := by
    have hh := int_two_choose_two (2*l)
    have h₁ : ((2*(q+l)-1 : ℕ) : ℤ) = 2*((q : ℤ)+(l : ℤ))-1 := by
      push_cast [Nat.cast_sub (show 1 ≤ 2*(q+l) by omega)]
      ring
    have h₂ : ((l-2 : ℕ) : ℤ) = (l : ℤ)-2 := Nat.cast_sub (by omega)
    have hc : (c : ℤ) = 2*(q : ℤ)+(l : ℤ)-2 := by
      dsimp [c]
      push_cast [Nat.cast_sub (show 2 ≤ 2*q+l by omega)]
      ring
    push_cast at hh
    have h : ((2*l).choose 2 : ℤ)+(l : ℤ)*(c : ℤ) =
        (l : ℤ)*(((2*(q+l)-1 : ℕ) : ℤ)+((l-2 : ℕ) : ℤ)) := by
      rw [hc,h₁,h₂]
      nlinarith only [hh]
    exact_mod_cast h
  change (2*t).choose 2 + a*c + (t-a)*b + _ ≤ _
  omega

#print axioms large_pair_saving_nat
#print axioms light_budget_pad_arithmetic
end StrongCliqueWeighted
