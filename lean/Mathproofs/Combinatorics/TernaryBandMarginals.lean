
import Std
namespace TernaryBands
def cnt {α : Type u} (p : α → Bool) : List α → Nat
  | [] => 0
  | x::xs => (if p x then 1 else 0) + cnt p xs
theorem marginal_intersection {α : Type u} (p q : α → Bool) (xs : List α) :
    cnt (fun x => p x && q x) xs ≤ min (cnt p xs) (cnt q xs) ∧
    cnt p xs + cnt q xs ≤ xs.length + cnt (fun x => p x && q x) xs := by
  induction xs with
  | nil => simp [cnt]
  | cons a as ih =>
    have hp : cnt (fun x => p x && q x) as ≤ cnt p as :=
      Nat.le_trans ih.1 (Nat.min_le_left _ _)
    have hq : cnt (fun x => p x && q x) as ≤ cnt q as :=
      Nat.le_trans ih.1 (Nat.min_le_right _ _)
    have hlo := ih.2
    cases ap : p a <;> cases aq : q a <;>
      simp only [cnt, ap, aq, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ite_false, ite_true, List.length_cons] <;>
      apply And.intro <;> first | (apply Nat.le_min.mpr; constructor <;> omega) | omega

theorem marginal_intersection_lower {α : Type u} (p q : α → Bool) (xs : List α) :
    cnt p xs + cnt q xs - xs.length ≤ cnt (fun x => p x && q x) xs := by
  have h := (marginal_intersection p q xs).2
  omega

theorem count_union_le {α : Type u} (p q : α → Bool) (xs : List α) :
    cnt (fun x => p x || q x) xs ≤ cnt p xs + cnt q xs := by
  induction xs with
  | nil => apply Nat.le_refl
  | cons a as ih =>
    cases ap : p a <;> cases aq : q a <;>
      simp only [cnt, ap, aq, Bool.false_or, Bool.true_or, Bool.false_eq_true,
        ite_false, ite_true] <;> omega

theorem count_three_aligned_upper {α : Type u}
    (p₀ p₁ p₂ q₀ q₁ q₂ : α → Bool) (xs : List α) :
    cnt (fun x => (p₀ x && q₀ x) || (p₁ x && q₁ x) || (p₂ x && q₂ x)) xs ≤
      min (cnt p₀ xs) (cnt q₀ xs) + min (cnt p₁ xs) (cnt q₁ xs) +
        min (cnt p₂ xs) (cnt q₂ xs) := by
  have hm₀ := (marginal_intersection p₀ q₀ xs).1
  have hm₁ := (marginal_intersection p₁ q₁ xs).1
  have hm₂ := (marginal_intersection p₂ q₂ xs).1
  have h₀₁ := count_union_le (fun x => p₀ x && q₀ x) (fun x => p₁ x && q₁ x) xs
  have hall := count_union_le (fun x => (p₀ x && q₀ x) || (p₁ x && q₁ x))
    (fun x => p₂ x && q₂ x) xs
  omega

theorem cnt_mono {α : Type u} (p q : α → Bool) (xs : List α)
    (h : ∀ a, p a = true → q a = true) : cnt p xs ≤ cnt q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    cases pa : p a <;> cases qa : q a
    all_goals try (simp only [cnt,pa,qa,Bool.false_eq_true,ite_false,ite_true]; omega)
    have hh := h a pa
    rw [qa] at hh
    contradiction
def firstColor (i : Fin 3) (x : Fin 3 × Fin 3) : Bool := decide (x.1 = i)
def secondColor (i : Fin 3) (x : Fin 3 × Fin 3) : Bool := decide (x.2 = i)
def agreement (x : Fin 3 × Fin 3) : Bool := decide (x.1 = x.2)
theorem alignment_lower (i : Fin 3) (xs : List (Fin 3 × Fin 3)) :
    cnt (firstColor i) xs + cnt (secondColor i) xs - xs.length ≤ cnt agreement xs := by
  apply Nat.le_trans (marginal_intersection_lower (firstColor i) (secondColor i) xs)
  apply cnt_mono
  intro ⟨a,b⟩ h
  simp [firstColor,secondColor] at h
  simp [agreement,h.1,h.2]
theorem agreement_as_three (a : Fin 3 × Fin 3) :
    agreement a =
      ((firstColor 0 a && secondColor 0 a) || (firstColor 1 a && secondColor 1 a) ||
       (firstColor 2 a && secondColor 2 a)) := by
  rcases a with ⟨v,w⟩
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by simp only [Fin.ext_iff]; omega
  have hw : w = 0 ∨ w = 1 ∨ w = 2 := by simp only [Fin.ext_iff]; omega
  rcases hv with h|h|h <;> rcases hw with j|j|j <;> rw [h,j] <;> decide
theorem alignment_upper (xs : List (Fin 3 × Fin 3)) :
    cnt agreement xs ≤
      min (cnt (firstColor 0) xs) (cnt (secondColor 0) xs) +
      min (cnt (firstColor 1) xs) (cnt (secondColor 1) xs) +
      min (cnt (firstColor 2) xs) (cnt (secondColor 2) xs) := by
  have hp := funext agreement_as_three
  rw [hp]
  exact count_three_aligned_upper (firstColor 0) (firstColor 1) (firstColor 2)
    (secondColor 0) (secondColor 1) (secondColor 2) xs


theorem cnt_append {α : Type u} (p : α → Bool) (a b : List α) :
    cnt p (a++b) = cnt p a + cnt p b := by
  induction a with
  | nil => simp [cnt]
  | cons x xs ih => simp [cnt, ih, Nat.add_assoc]
def blockLo (xs : List (Fin 3 × Fin 3)) : Nat :=
  max (cnt (firstColor 0) xs + cnt (secondColor 0) xs - xs.length)
    (max (cnt (firstColor 1) xs + cnt (secondColor 1) xs - xs.length)
      (cnt (firstColor 2) xs + cnt (secondColor 2) xs - xs.length))
def blockHi (xs : List (Fin 3 × Fin 3)) : Nat :=
  min (cnt (firstColor 0) xs) (cnt (secondColor 0) xs) +
  min (cnt (firstColor 1) xs) (cnt (secondColor 1) xs) +
  min (cnt (firstColor 2) xs) (cnt (secondColor 2) xs)
theorem block_marginal_bounds (b : List (Fin 3 × Fin 3)) :
    blockLo b ≤ cnt agreement b ∧ cnt agreement b ≤ blockHi b := by
  refine ⟨?_,alignment_upper b⟩
  unfold blockLo
  exact Nat.max_le.mpr ⟨alignment_lower 0 b, Nat.max_le.mpr ⟨alignment_lower 1 b,alignment_lower 2 b⟩⟩
theorem partition_marginal_bounds (bs : List (List (Fin 3 × Fin 3))) :
    (bs.map blockLo).sum ≤ cnt agreement bs.flatten ∧
      cnt agreement bs.flatten ≤ (bs.map blockHi).sum := by
  induction bs with
  | nil => simp [cnt]
  | cons a as ih =>
    have h := block_marginal_bounds a
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, cnt_append]
    omega

end TernaryBands
#print axioms TernaryBands.marginal_intersection_lower
#print axioms TernaryBands.count_three_aligned_upper

#print axioms TernaryBands.marginal_intersection

#print axioms TernaryBands.alignment_lower
#print axioms TernaryBands.alignment_upper

#print axioms TernaryBands.partition_marginal_bounds

