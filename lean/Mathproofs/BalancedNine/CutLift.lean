import Mathlib

/-! Counting the two extensions of a cut on a distinguished half. -/
namespace Mathproofs.BalancedNine.CutLift

open scoped BigOperators

def zeros {α : Type*} (s : Finset α) (f : α → Bool) : ℕ :=
  ∑ x ∈ s, if f x then 0 else 1

def innerZeros {α : Type*} (s : Finset α) (f outer : α → Bool) : ℕ :=
  ∑ x ∈ s, if outer x then 0 else if f x then 0 else 1

def outsideCount {α : Type*} (s : Finset α) (outer : α → Bool) : ℕ :=
  ∑ x ∈ s, if outer x then 1 else 0

def flipOutside {α : Type*} (f outer : α → Bool) (x : α) : Bool :=
  if outer x then !(f x) else f x

/-- The zero cells agree inside, and partition the outside between them. -/
theorem zero_sum {α : Type*} (s : Finset α) (f outer : α → Bool) :
    zeros s f + zeros s (flipOutside f outer) =
      (innerZeros s f outer + innerZeros s f outer) + outsideCount s outer := by
  unfold zeros innerZeros outsideCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hf : f x <;> cases ho : outer x <;> simp [hf, ho, flipOutside]

/-- One of the two extensions contains at most half of the outside. -/
theorem one_small_extension {α : Type*} (s : Finset α) (f outer : α → Bool) :
    zeros s f ≤ innerZeros s f outer + outsideCount s outer / 2 ∨
    zeros s (flipOutside f outer) ≤ innerZeros s f outer + outsideCount s outer / 2 := by
  have h := zero_sum s f outer
  omega

theorem no_size_thirteen_extension {α : Type*} (s : Finset α) (f outer : α → Bool)
    (hi : innerZeros s f outer = 2) (ho : outsideCount s outer = 21) :
    ¬ (13 ≤ zeros s f ∧ 13 ≤ zeros s (flipOutside f outer)) := by
  intro h
  have hb := one_small_extension s f outer
  rw [hi, ho] at hb
  omega

def finalFiveFlipMasks : Fin 14 → ℕ :=
  ![0, 1, 2, 4, 8, 16, 32, 64, 15, 44, 55, 79, 84, 87]

def twoBitCut (i : Fin 14) : Bool :=
  (finalFiveFlipMasks i).testBit 0 == (finalFiveFlipMasks i).testBit 1

theorem final_two_bit_cut : zeros Finset.univ twoBitCut = 2 := by decide

theorem twelve_thirteen_split {α : Type*} (s : Finset α) (f outer : α → Bool)
    (hi : innerZeros s f outer = 2) (ho : outsideCount s outer = 21)
    (ha : 12 ≤ zeros s f) (hb : 12 ≤ zeros s (flipOutside f outer)) :
    (zeros s f = 12 ∧ zeros s (flipOutside f outer) = 13) ∨
    (zeros s f = 13 ∧ zeros s (flipOutside f outer) = 12) := by
  have h := zero_sum s f outer
  rw [hi, ho] at h
  omega

def affineValue {n : ℕ} (a : Fin n → ZMod 2) (b : ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  (∑ i, a i * x i) + b

theorem affineValue_add {n : ℕ} (a c : Fin n → ZMod 2) (b d : ZMod 2)
    (x : Fin n → ZMod 2) :
    affineValue (a+c) (b+d) x = affineValue a b x + affineValue c d x := by
  simp only [affineValue, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

def bit (a : ZMod 2) : Bool := decide (a = 1)

theorem bit_add (a b : ZMod 2) :
    bit (a+b) = (if bit b then !(bit a) else bit a) := by
  fin_cases a <;> fin_cases b <;> decide

/-- If both input cuts are affine, reversing the first outside the
distinguished half is the affine cut obtained by adding their coefficients. -/
theorem affine_cut_flip {n : ℕ} (a c : Fin n → ZMod 2) (b d : ZMod 2) :
    flipOutside (fun x => bit (affineValue a b x)) (fun x => bit (affineValue c d x)) =
       (fun x => bit (affineValue (a+c) (b+d) x)) := by
  funext x
  rw [affineValue_add, bit_add]
  rfl

/-- The two local points cannot occur if every nonconstant affine cut
has at least thirteen zeros on the ambient finite set. -/
theorem affine_minimum_thirteen_obstruction {n : ℕ}
    (s : Finset (Fin n → ZMod 2)) (a c : Fin n → ZMod 2) (b d : ZMod 2)
    (hmin : ∀ (u : Fin n → ZMod 2) (v : ZMod 2),
      (∃ x ∈ s, ∃ y ∈ s, bit (affineValue u v x) ≠ bit (affineValue u v y)) →
      13 ≤ zeros s (fun x => bit (affineValue u v x)))
    (hi : innerZeros s (fun x => bit (affineValue a b x))
      (fun x => bit (affineValue c d x)) = 2)
    (ho : outsideCount s (fun x => bit (affineValue c d x)) = 21)
    (hw : ∃ x ∈ s, ∃ y ∈ s, bit (affineValue c d x) = false ∧
      bit (affineValue c d y) = false ∧ bit (affineValue a b x) ≠ bit (affineValue a b y)) :
    False := by
  rcases hw with ⟨x, hx, y, hy, hox, hoy, hxy⟩
  have h₁ := hmin a b ⟨x, hx, y, hy, hxy⟩
  have h₂ := hmin (a+c) (b+d) (by
    refine ⟨x, hx, y, hy, ?_⟩
    rw [affineValue_add, affineValue_add, bit_add, bit_add]
    simpa [hox, hoy] using hxy)
  rw [← affine_cut_flip] at h₂
  exact no_size_thirteen_extension _ _ _ hi ho ⟨h₁, h₂⟩

#print axioms affine_minimum_thirteen_obstruction

#print axioms twelve_thirteen_split
#print axioms affine_cut_flip

#print axioms zero_sum
#print axioms one_small_extension
#print axioms no_size_thirteen_extension
#print axioms final_two_bit_cut

end Mathproofs.BalancedNine.CutLift
