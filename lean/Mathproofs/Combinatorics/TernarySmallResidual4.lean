import Mathproofs.Combinatorics.TernarySmallResidual

namespace OneCenterBudget
open TernaryContingency TernaryNumericRows TernaryForcedRows
open ExactPairConvolution (dot)
open TernaryCover (bit)

theorem dot_mono_generic {α : Type} (h : ExactPairConvolution.Histogram α)
    (f g : α → Nat) (hle : ∀ x, f x ≤ g x) : dot h f ≤ dot h g := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    exact Nat.add_le_add (Nat.mul_le_mul_left b (hle a)) ih

theorem good_mono (k i j : Nat) (hij : i≤j) (x : ColorCounts) (h : good k i x = true) :
    good k j x = true := by
  simp only [good,goodColor,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩,⟨h₄,h₅⟩⟩
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_⟩⟩ <;> omega

theorem badTable_antitone (k i j : Nat) (hij : i≤j) (p : ColorCounts) :
    badTable k j p ≤ badTable k i p := by
  unfold badTable twoRowProducts
  apply dot_mono_generic
  intro a
  apply dot_mono_generic
  intro b
  by_cases ha : allow (shell k) a b
  · simp only [ite_eq_left ha]
    apply Nat.mul_le_mul_left
    cases h : good k i (cyclicCounts (a,b,forced (shell k) a b))
    · cases h' : good k j (cyclicCounts (a,b,forced (shell k) a b)) <;> simp [bit,h,h']
    · have hh := good_mono k i j hij _ h
      simp [bit,h,hh]
  · simp [ha]

theorem foldl_max_mono {α : Type} (xs : List α) (f g : α → Nat)
    (hle : ∀ x, f x ≤ g x) (a b : Nat) (h : a≤b) :
    xs.foldl (fun q x => max q (f x)) a ≤
      xs.foldl (fun q x => max q (g x)) b := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    exact Nat.max_le.mpr
      ⟨Nat.le_trans h (Nat.le_max_left _ _),Nat.le_trans (hle x) (Nat.le_max_right _ _)⟩

theorem worst_antitone (k i j : Nat) (hij : i≤j) : worst k j ≤ worst k i := by
  unfold worst
  exact foldl_max_mono _ _ _ (badTable_antitone k i j hij) _ _ (Nat.le_refl _)

#print axioms worst_antitone
end OneCenterBudget
namespace OneCenterBudget
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
theorem w42 : worst 4 2 = 44679 := by decide +kernel
#print axioms w42
theorem w43 : worst 4 3 = 17463 := by decide +kernel
#print axioms w43
theorem w44 : worst 4 4 = 4263 := by decide +kernel
#print axioms w44
theorem budget4_lt : budget 4 < shellSize 4 := by
  change [worst 4 2,worst 4 3,worst 4 4,worst 4 5,worst 4 6,worst 4 7,worst 4 8].sum < shellSize 4
  rw [w42,w43,w44]
  have h5 := worst_antitone 4 4 5 (by decide)
  have h6 := worst_antitone 4 4 6 (by decide)
  have h7 := worst_antitone 4 4 7 (by decide)
  have h8 := worst_antitone 4 4 8 (by decide)
  rw [w44] at h5 h6 h7 h8
  have hm : shellSize 4 = 90090 := by decide +kernel
  rw [hm]
  simp only [List.sum_cons,List.sum_nil]
  omega
#print axioms budget4_lt
end OneCenterBudget

