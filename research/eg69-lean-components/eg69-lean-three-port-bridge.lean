import Std

set_option autoImplicit false

namespace EGThreePort

abbrev Triple := Bool × Bool × Bool

def gap (a b : Bool) : Nat := if a = b then 0 else 1

def hamming (a b : Triple) : Nat :=
  gap a.1 b.1 + gap a.2.1 b.2.1 + gap a.2.2 b.2.2

theorem tail_eq_of_first_ne {a b : Triple} (hne : a.1 ≠ b.1)
    (hd : hamming a b ≤ 1) : a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 := by
  have h1 : gap a.1 b.1 = 1 := by simp [gap, hne]
  unfold hamming at hd
  have h2 : gap a.2.1 b.2.1 = 0 := by omega
  have h3 : gap a.2.2 b.2.2 = 0 := by omega
  exact ⟨by simpa [gap] using h2, by simpa [gap] using h3⟩

theorem fixed_tail_of_first_varies {P : Triple → Prop}
    (close : ∀ a b : Triple, P a → P b → hamming a b ≤ 1)
    {a b : Triple} (ha : P a) (hb : P b) (hne : a.1 ≠ b.1) :
    ∀ c : Triple, P c → c.2.1 = a.2.1 ∧ c.2.2 = a.2.2 := by
  intro c hc
  by_cases h : c.1 = a.1
  · have hcb : c.1 ≠ b.1 := by simpa [h] using hne
    obtain ⟨h2, h3⟩ := tail_eq_of_first_ne hcb (close c b hc hb)
    obtain ⟨h4, h5⟩ := tail_eq_of_first_ne hne (close a b ha hb)
    exact ⟨h2.trans h4.symm, h3.trans h5.symm⟩
  · exact tail_eq_of_first_ne h (close c a hc ha)

def rotate (a : Triple) : Triple := (a.2.1, a.2.2, a.1)

theorem hamming_rotate (a b : Triple) : hamming (rotate a) (rotate b) = hamming a b := by
  simp only [hamming, rotate]
  omega

theorem two_constant_coordinates (P : Triple → Prop)
    (close : ∀ a b : Triple, P a → P b → hamming a b ≤ 1) :
    (∃ x y : Bool, ∀ c : Triple, P c → c.1 = x ∧ c.2.1 = y) ∨
    (∃ x z : Bool, ∀ c : Triple, P c → c.1 = x ∧ c.2.2 = z) ∨
    (∃ y z : Bool, ∀ c : Triple, P c → c.2.1 = y ∧ c.2.2 = z) := by
  classical
  by_cases hs : ∃ a : Triple, P a
  · obtain ⟨a, ha⟩ := hs
    by_cases h₁ : ∃ b : Triple, P b ∧ a.1 ≠ b.1
    · obtain ⟨b, hb, hne⟩ := h₁
      exact Or.inr (Or.inr ⟨a.2.1, a.2.2, fixed_tail_of_first_varies close ha hb hne⟩)
    · have fixed₁ : ∀ c : Triple, P c → c.1 = a.1 := by
        intro c hc
        apply Classical.byContradiction
        intro h
        exact h₁ ⟨c, hc, Ne.symm h⟩
      by_cases h₂ : ∃ b : Triple, P b ∧ a.2.1 ≠ b.2.1
      · obtain ⟨b, hb, hne⟩ := h₂
        let Q : Triple → Prop := fun d => ∃ c : Triple, P c ∧ rotate c = d
        have closeQ : ∀ u v : Triple, Q u → Q v → hamming u v ≤ 1 := by
          intro u v hu hv
          obtain ⟨u', hu', rfl⟩ := hu
          obtain ⟨v', hv', rfl⟩ := hv
          rw [hamming_rotate]
          exact close u' v' hu' hv'
        exact Or.inr (Or.inl ⟨a.1, a.2.2, fun c hc => by
          have t := fixed_tail_of_first_varies (P := Q) closeQ
            (a := rotate a) (b := rotate b) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hne
            (rotate c) ⟨c, hc, rfl⟩
          exact ⟨fixed₁ c hc, t.1⟩⟩)
      · exact Or.inl ⟨a.1, a.2.1, fun c hc => ⟨fixed₁ c hc, by
          apply Classical.byContradiction
          intro h
          exact h₂ ⟨c, hc, Ne.symm h⟩⟩⟩
  · exact Or.inl ⟨false, false, fun c hc => False.elim (hs ⟨c, hc⟩)⟩

theorem lower_bounds_of_exterior (p e r : Nat) (_hr : r ≤ 1)
    (he : 4 ≤ e) (hcount : p = 1 + 6 + (24 - 2*r) + e) :
    (r = 0 → 35 ≤ p) ∧ (r = 1 → 33 ≤ p) := by omega

theorem three_arm_lower_bound (n a b c : Nat)
    (h : n = 15 + 2 + a + b + c)
    (ha : 67 < a) (hb : 67 < b) (hc : 67 < c)
    (oa : a % 2 = 1) (ob : b % 2 = 1) (oc : c % 2 = 1) :
    224 ≤ n := by omega

#print axioms two_constant_coordinates
#print axioms lower_bounds_of_exterior
#print axioms three_arm_lower_bound

end EGThreePort
