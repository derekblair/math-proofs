import TwoPairs.Model
import TwoPairs.CensusDefs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

namespace TwoPairs

open Finset Census

theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by simp [Nat.ble_eq.mpr h'] at h
    simp only [Bool.cond_false]; omega
  · have : a ≤ b := Nat.ble_eq.mp h
    simp only [Bool.cond_true]; omega

theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by simp [Nat.ble_eq.mpr h'] at h
    simp only [Bool.cond_false]; omega
  · have : a ≤ b := Nat.ble_eq.mp h
    simp only [Bool.cond_true]; omega

theorem c2_eq (m : ℕ) : c2 m = m.choose 2 := by
  rw [Nat.choose_two_right]; rfl

theorem c3_eq (m : ℕ) : c3 m = m.choose 3 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp only [c3, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  have : Nat.factorial 3 = 6 := rfl
  rw [this]; congr 1; ring

theorem c4_eq (m : ℕ) : c4 m = m.choose 4 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp only [c4, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  have : Nat.factorial 4 = 24 := rfl
  rw [this]; congr 1; ring

/-! ### Strictly decreasing tuples in an interval -/

/-- pairs `y < x` in `[A, B]` -/
theorem card_dec2 (A B : ℕ) :
    #((Icc A B ×ˢ Icc A B).filter (fun x => x.2 < x.1)) = (B + 1 - A).choose 2 := by
  induction B with
  | zero =>
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · decide
    · rw [Finset.Icc_eq_empty (by omega), show 0 + 1 - A = 0 by omega]; simp
  | succ B ih =>
    rcases Nat.lt_or_ge (B + 1) A with hlt | hge
    · rw [Finset.Icc_eq_empty (by omega), show B + 1 + 1 - A = 0 by omega]; simp
    · have hset : (Icc A (B + 1) ×ˢ Icc A (B + 1)).filter (fun x => x.2 < x.1) =
          (Icc A B ×ˢ Icc A B).filter (fun x => x.2 < x.1) ∪ ({B + 1} ×ˢ Icc A B) := by
        ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_Icc, mem_union, mem_singleton]; omega
      have hdisj :
          Disjoint ((Icc A B ×ˢ Icc A B).filter (fun x => x.2 < x.1)) ({B + 1} ×ˢ Icc A B) := by
        rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
        simp only [mem_filter, mem_product, mem_Icc, mem_singleton] at h1 h2; omega
      rw [hset, card_union_of_disjoint hdisj, ih, card_product, card_singleton, Nat.card_Icc,
        show B + 1 + 1 - A = (B + 1 - A) + 1 by omega, Nat.choose_succ_succ', Nat.choose_one_right]
      ring

/-- triples `z < y < x` in `[A, B]` -/
theorem card_dec3 (A B : ℕ) :
    #((Icc A B ×ˢ Icc A B ×ˢ Icc A B).filter (fun x => x.2.1 < x.1 ∧ x.2.2 < x.2.1)) =
      (B + 1 - A).choose 3 := by
  induction B with
  | zero =>
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · decide
    · rw [Finset.Icc_eq_empty (by omega), show 0 + 1 - A = 0 by omega]; simp
  | succ B ih =>
    rcases Nat.lt_or_ge (B + 1) A with hlt | hge
    · rw [Finset.Icc_eq_empty (by omega), show B + 1 + 1 - A = 0 by omega]; simp
    · have hset : (Icc A (B + 1) ×ˢ Icc A (B + 1) ×ˢ Icc A (B + 1)).filter
            (fun x => x.2.1 < x.1 ∧ x.2.2 < x.2.1) =
          (Icc A B ×ˢ Icc A B ×ˢ Icc A B).filter (fun x => x.2.1 < x.1 ∧ x.2.2 < x.2.1) ∪
            ({B + 1} ×ˢ (Icc A B ×ˢ Icc A B).filter (fun x => x.2 < x.1)) := by
        ext ⟨x, y, z⟩; simp only [mem_filter, mem_product, mem_Icc, mem_union, mem_singleton]; omega
      have hdisj : Disjoint ((Icc A B ×ˢ Icc A B ×ˢ Icc A B).filter
            (fun x => x.2.1 < x.1 ∧ x.2.2 < x.2.1))
          ({B + 1} ×ˢ (Icc A B ×ˢ Icc A B).filter (fun x => x.2 < x.1)) := by
        rw [Finset.disjoint_left]; rintro ⟨x, y, z⟩ h1 h2
        simp only [mem_filter, mem_product, mem_Icc, mem_singleton] at h1 h2; omega
      rw [hset, card_union_of_disjoint hdisj, ih, card_product, card_singleton, card_dec2,
        show B + 1 + 1 - A = (B + 1 - A) + 1 by omega, Nat.choose_succ_succ' _ 2]
      ring

/-- quadruples `w < z < y < x` in `[A, B]` -/
theorem card_dec4 (A B : ℕ) :
    #((Icc A B ×ˢ Icc A B ×ˢ Icc A B ×ˢ Icc A B).filter
        (fun x => x.2.1 < x.1 ∧ x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.2.1)) = (B + 1 - A).choose 4 := by
  induction B with
  | zero =>
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · decide
    · rw [Finset.Icc_eq_empty (by omega), show 0 + 1 - A = 0 by omega]; simp
  | succ B ih =>
    rcases Nat.lt_or_ge (B + 1) A with hlt | hge
    · rw [Finset.Icc_eq_empty (by omega), show B + 1 + 1 - A = 0 by omega]; simp
    · have hset : (Icc A (B + 1) ×ˢ Icc A (B + 1) ×ˢ Icc A (B + 1) ×ˢ Icc A (B + 1)).filter
            (fun x => x.2.1 < x.1 ∧ x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.2.1) =
          (Icc A B ×ˢ Icc A B ×ˢ Icc A B ×ˢ Icc A B).filter
            (fun x => x.2.1 < x.1 ∧ x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.2.1) ∪
            ({B + 1} ×ˢ (Icc A B ×ˢ Icc A B ×ˢ Icc A B).filter
              (fun x => x.2.1 < x.1 ∧ x.2.2 < x.2.1)) := by
        ext ⟨x, y, z, w⟩; simp only [mem_filter, mem_product, mem_Icc, mem_union, mem_singleton]
        omega
      have hdisj : Disjoint ((Icc A B ×ˢ Icc A B ×ˢ Icc A B ×ˢ Icc A B).filter
            (fun x => x.2.1 < x.1 ∧ x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.2.1))
          ({B + 1} ×ˢ (Icc A B ×ˢ Icc A B ×ˢ Icc A B).filter
              (fun x => x.2.1 < x.1 ∧ x.2.2 < x.2.1)) := by
        rw [Finset.disjoint_left]; rintro ⟨x, y, z, w⟩ h1 h2
        simp only [mem_filter, mem_product, mem_Icc, mem_singleton] at h1 h2; omega
      rw [hset, card_union_of_disjoint hdisj, ih, card_product, card_singleton, card_dec3,
        show B + 1 + 1 - A = (B + 1 - A) + 1 by omega, Nat.choose_succ_succ' _ 3]
      ring

/-! ### Product splitting -/

theorem card_filter_fst2 {α β γ : Type*} (s : Finset α) (t : Finset β) (r : Finset γ)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    #((s ×ˢ t ×ˢ r).filter fun x => R x.1 x.2.1) = #((s ×ˢ t).filter fun x => R x.1 x.2) * #r := by
  simp only [card_filter, sum_product, sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : R a b <;> simp [h]

theorem card_filter_snd {α β : Type*} (s : Finset α) (t : Finset β) (R : β → Prop)
    [DecidablePred R] : #((s ×ˢ t).filter fun x => R x.2) = #s * #(t.filter R) := by
  rw [filter_product_right, card_product]

theorem card_filter_fst3 {α β γ δ : Type*} (s : Finset α) (t : Finset β) (r : Finset γ)
    (w : Finset δ) (R : α → β → γ → Prop) [∀ a b c, Decidable (R a b c)] :
    #((s ×ˢ t ×ˢ r ×ˢ w).filter fun x => R x.1 x.2.1 x.2.2.1) =
      #((s ×ˢ t ×ˢ r).filter fun x => R x.1 x.2.1 x.2.2) * #w := by
  simp only [card_filter, sum_product, sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  by_cases h : R a b c <;> simp [h]

theorem card_filter_pairs {α β γ δ : Type*} (s : Finset α) (t : Finset β) (r : Finset γ)
    (w : Finset δ) (R : α → β → Prop) (S : γ → δ → Prop) [∀ a b, Decidable (R a b)]
    [∀ c d, Decidable (S c d)] :
    #((s ×ˢ t ×ˢ r ×ˢ w).filter fun x => R x.1 x.2.1 ∧ S x.2.2.1 x.2.2.2) =
      #((s ×ˢ t).filter fun x => R x.1 x.2) * #((r ×ˢ w).filter fun x => S x.1 x.2) := by
  rw [← card_product]
  refine card_nbij' (fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)))
    (fun y => (y.1.1, y.1.2, y.2.1, y.2.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, coe_product, Set.mem_prod] at hx ⊢
    tauto
  · intro y hy
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, coe_product, Set.mem_prod] at hy ⊢
    tauto
  · intro x _; rfl
  · intro y _; rfl

theorem ie3 {β : Type*} (s : Finset β) (p q r : β → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred r] :
    #(s.filter fun x => ¬ p x ∧ ¬ q x ∧ ¬ r x) + #(s.filter p) + #(s.filter q) + #(s.filter r) +
        #(s.filter fun x => p x ∧ q x ∧ r x) =
      #s + #(s.filter fun x => p x ∧ q x) + #(s.filter fun x => p x ∧ r x) +
        #(s.filter fun x => q x ∧ r x) := by
  rw [card_eq_sum_ones s]
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : p x <;> by_cases hq : q x <;> by_cases hr : r x <;> simp [hp, hq, hr]

/-! ### The counting formula -/

/-- Inclusion–exclusion for weakly increasing 4-tuples, for nondecreasing bound vectors. -/
theorem card_mono4_tight {L0 L1 L2 L3 U0 U1 U2 U3 : ℕ}
    (hL1 : L0 ≤ L1) (hL2 : L1 ≤ L2) (hL3 : L2 ≤ L3) (hU1 : U0 ≤ U1) (hU2 : U1 ≤ U2)
    (hU3 : U2 ≤ U3) :
    #((Icc L0 U0 ×ˢ Icc L1 U1 ×ˢ Icc L2 U2 ×ˢ Icc L3 U3).filter
      (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2)) =
      iePos L0 L1 L2 L3 U0 U1 U2 U3 := by
  set I0 := Icc L0 U0
  set I1 := Icc L1 U1
  set I2 := Icc L2 U2
  set I3 := Icc L3 U3
  have hM : (I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter
      (fun x => ¬ x.2.1 < x.1 ∧ ¬ x.2.2.1 < x.2.1 ∧ ¬ x.2.2.2 < x.2.2.1) =
      (I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter
      (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2) :=
    filter_congr fun x _ => by omega
  -- interval reductions
  have e01 : (I0 ×ˢ I1).filter (fun y => y.2 < y.1) =
      (Icc L1 U0 ×ˢ Icc L1 U0).filter (fun y => y.2 < y.1) := by
    ext ⟨a, b⟩; simp only [I0, I1, mem_filter, mem_product, mem_Icc]; omega
  have e12 : (I1 ×ˢ I2).filter (fun y => y.2 < y.1) =
      (Icc L2 U1 ×ˢ Icc L2 U1).filter (fun y => y.2 < y.1) := by
    ext ⟨a, b⟩; simp only [I1, I2, mem_filter, mem_product, mem_Icc]; omega
  have e23 : (I2 ×ˢ I3).filter (fun y => y.2 < y.1) =
      (Icc L3 U2 ×ˢ Icc L3 U2).filter (fun y => y.2 < y.1) := by
    ext ⟨a, b⟩; simp only [I2, I3, mem_filter, mem_product, mem_Icc]; omega
  have e012 : (I0 ×ˢ I1 ×ˢ I2).filter (fun y => y.2.1 < y.1 ∧ y.2.2 < y.2.1) =
      (Icc L2 U0 ×ˢ Icc L2 U0 ×ˢ Icc L2 U0).filter (fun y => y.2.1 < y.1 ∧ y.2.2 < y.2.1) := by
    ext ⟨a, b, c⟩; simp only [I0, I1, I2, mem_filter, mem_product, mem_Icc]; omega
  have e123 : (I1 ×ˢ I2 ×ˢ I3).filter (fun y => y.2.1 < y.1 ∧ y.2.2 < y.2.1) =
      (Icc L3 U1 ×ˢ Icc L3 U1 ×ˢ Icc L3 U1).filter (fun y => y.2.1 < y.1 ∧ y.2.2 < y.2.1) := by
    ext ⟨a, b, c⟩; simp only [I1, I2, I3, mem_filter, mem_product, mem_Icc]; omega
  have e0123 : (I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter
      (fun x => x.2.1 < x.1 ∧ x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.2.1) =
      (Icc L3 U0 ×ˢ Icc L3 U0 ×ˢ Icc L3 U0 ×ˢ Icc L3 U0).filter
      (fun x => x.2.1 < x.1 ∧ x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.2.1) := by
    ext ⟨a, b, c, d⟩; simp only [I0, I1, I2, I3, mem_filter, mem_product, mem_Icc]; omega
  -- the eight terms
  have cI0 : #I0 = U0 + 1 - L0 := Nat.card_Icc _ _
  have cI1 : #I1 = U1 + 1 - L1 := Nat.card_Icc _ _
  have cI2 : #I2 = U2 + 1 - L2 := Nat.card_Icc _ _
  have cI3 : #I3 = U3 + 1 - L3 := Nat.card_Icc _ _
  have tB : #(I0 ×ˢ I1 ×ˢ I2 ×ˢ I3) =
      (U0 + 1 - L0) * (U1 + 1 - L1) * (U2 + 1 - L2) * (U3 + 1 - L3) := by
    rw [card_product, card_product, card_product, cI0, cI1, cI2, cI3]; ring
  have tP : #((I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter fun x => x.2.1 < x.1) =
      c2 (U0 + 1 - L1) * (U2 + 1 - L2) * (U3 + 1 - L3) := by
    rw [card_filter_fst2 I0 I1 (I2 ×ˢ I3) (fun a b => b < a), e01, card_dec2, card_product, cI2,
      cI3, c2_eq]; ring
  have tQ : #((I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter fun x => x.2.2.1 < x.2.1) =
      (U0 + 1 - L0) * c2 (U1 + 1 - L2) * (U3 + 1 - L3) := by
    rw [card_filter_snd I0 (I1 ×ˢ I2 ×ˢ I3) (fun y => y.2.1 < y.1),
      card_filter_fst2 I1 I2 I3 (fun a b => b < a), e12, card_dec2, cI0, cI3, c2_eq]; ring
  have tR : #((I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter fun x => x.2.2.2 < x.2.2.1) =
      (U0 + 1 - L0) * (U1 + 1 - L1) * c2 (U2 + 1 - L3) := by
    rw [card_filter_snd I0 (I1 ×ˢ I2 ×ˢ I3) (fun y => y.2.2 < y.2.1),
      card_filter_snd I1 (I2 ×ˢ I3) (fun z => z.2 < z.1), e23, card_dec2, cI0, cI1, c2_eq]; ring
  have tPQ : #((I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter fun x => x.2.1 < x.1 ∧ x.2.2.1 < x.2.1) =
      c3 (U0 + 1 - L2) * (U3 + 1 - L3) := by
    rw [card_filter_fst3 I0 I1 I2 I3 (fun a b c => b < a ∧ c < b), e012, card_dec3, cI3, c3_eq]
  have tPR : #((I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter fun x => x.2.1 < x.1 ∧ x.2.2.2 < x.2.2.1) =
      c2 (U0 + 1 - L1) * c2 (U2 + 1 - L3) := by
    rw [card_filter_pairs I0 I1 I2 I3 (fun a b => b < a) (fun c d => d < c), e01, e23,
      card_dec2, card_dec2, c2_eq, c2_eq]
  have tQR : #((I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter fun x => x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.2.1) =
      (U0 + 1 - L0) * c3 (U1 + 1 - L3) := by
    rw [card_filter_snd I0 (I1 ×ˢ I2 ×ˢ I3) (fun y => y.2.1 < y.1 ∧ y.2.2 < y.2.1), e123,
      card_dec3, cI0, c3_eq]
  have tPQR : #((I0 ×ˢ I1 ×ˢ I2 ×ˢ I3).filter
      fun x => x.2.1 < x.1 ∧ x.2.2.1 < x.2.1 ∧ x.2.2.2 < x.2.2.1) = c4 (U0 + 1 - L3) := by
    rw [e0123, card_dec4, c4_eq]
  -- `hIE` is introduced last: rewriting an early hypothesis of this large context with
  -- `rw ... at` exhausts memory on Lean 4.35.
  have hIE := ie3 (I0 ×ˢ I1 ×ˢ I2 ×ˢ I3) (fun x => x.2.1 < x.1) (fun x => x.2.2.1 < x.2.1)
    (fun x => x.2.2.2 < x.2.2.1)
  rw [hM, tB, tP, tQ, tR, tPQ, tPR, tQR, tPQR] at hIE
  unfold iePos
  omega

theorem cond_ble4 (a b c d e f g h : ℕ) :
    (Nat.ble a b && Nat.ble c d && Nat.ble e f && Nat.ble g h) = true ↔
      a ≤ b ∧ c ≤ d ∧ e ≤ f ∧ g ≤ h := by
  simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc]

/-- **Counting formula** (Proposition 5.1): `cnt4` counts weakly increasing 4-tuples in an
arbitrary box. -/
theorem card_mono4 (l0 l1 l2 l3 u0 u1 u2 u3 : ℕ) :
    #((Icc l0 u0 ×ˢ Icc l1 u1 ×ˢ Icc l2 u2 ×ˢ Icc l3 u3).filter
      (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2)) =
      cnt4 l0 l1 l2 l3 u0 u1 u2 u3 := by
  have hcnt : cnt4 l0 l1 l2 l3 u0 u1 u2 u3 =
      ieT l0 (max l0 l1) (max (max l0 l1) l2) (max (max (max l0 l1) l2) l3)
        (min u0 (min u1 (min u2 u3))) (min u1 (min u2 u3)) (min u2 u3) u3 := by
    simp only [cnt4, tL2, tL3, tU3, tU2, tU1, mx_eq, mn_eq]
  have hset : (Icc l0 u0 ×ˢ Icc l1 u1 ×ˢ Icc l2 u2 ×ˢ Icc l3 u3).filter
      (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2) =
      (Icc l0 (min u0 (min u1 (min u2 u3))) ×ˢ Icc (max l0 l1) (min u1 (min u2 u3)) ×ˢ
        Icc (max (max l0 l1) l2) (min u2 u3) ×ˢ Icc (max (max (max l0 l1) l2) l3) u3).filter
      (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2) := by
    ext ⟨a, b, c, d⟩; simp only [mem_filter, mem_product, mem_Icc]; omega
  rw [hcnt, hset]
  unfold ieT
  by_cases hne : l0 ≤ min u0 (min u1 (min u2 u3)) ∧ max l0 l1 ≤ min u1 (min u2 u3) ∧
      max (max l0 l1) l2 ≤ min u2 u3 ∧ max (max (max l0 l1) l2) l3 ≤ u3
  · rw [(cond_ble4 _ _ _ _ _ _ _ _).mpr hne, Bool.cond_true]
    exact card_mono4_tight (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hf : (Nat.ble l0 (min u0 (min u1 (min u2 u3))) && Nat.ble (max l0 l1) (min u1 (min u2 u3))
        && Nat.ble (max (max l0 l1) l2) (min u2 u3) &&
        Nat.ble (max (max (max l0 l1) l2) l3) u3) = false := by
      rw [← Bool.not_eq_true, cond_ble4]; exact hne
    rw [hf, Bool.cond_false, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨a, b, c, d⟩ hx; simp only [mem_product, mem_Icc] at hx; omega

end TwoPairs
