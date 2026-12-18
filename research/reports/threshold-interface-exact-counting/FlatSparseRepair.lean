import Std
namespace FlatSparseRepair

def isum {α : Type} (L : List α) (f : α → Int) : Int := (L.map f).sum

theorem sum_add {α : Type} (L : List α) (f g : α → Int) :
    isum L (fun x => f x + g x) = isum L f + isum L g := by
  induction L with
  | nil => simp [isum]
  | cons x xs ih =>
    simp [isum] at ih ⊢
    omega

theorem sum_sub {α : Type} (L : List α) (f g : α → Int) :
    isum L (fun x => f x - g x) = isum L f - isum L g := by
  induction L with
  | nil => simp [isum]
  | cons x xs ih =>
    simp [isum] at ih ⊢
    omega

theorem sum_scale {α : Type} (L : List α) (c : Int) (f : α → Int) :
    isum L (fun x => c * f x) = c * isum L f := by
  induction L with
  | nil => simp [isum]
  | cons x xs ih =>
    simp only [isum, List.map_cons, List.sum_cons] at *
    rw [ih, Int.mul_add]

theorem interchange {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    isum A (fun a => isum B (f a)) = isum B (fun b => isum A (fun a => f a b)) := by
  induction A with
  | nil =>
    change 0 = isum B (fun _ => 0)
    induction B with
    | nil => rfl
    | cons b bs ih => simpa [isum] using ih
  | cons a as ih =>
    change isum B (f a) + isum as (fun a => isum B (f a)) =
      isum B (fun b => f a b + isum as (fun a => f a b))
    rw [sum_add, ih]

theorem repair {α : Type} (L : List α) (high : α → Bool) (f g : α → Int)
    (agree : ∀ x ∈ L, high x = false → f x = g x) :
    isum L f = isum L g + isum (L.filter high) (fun x => f x - g x) := by
  induction L with
  | nil => simp [isum]
  | cons x xs ih =>
    have hi := ih (fun y hy => agree y (by simp [hy]))
    cases h : high x
    · have hx := agree x (by simp) h
      simp [isum, h, hx] at hi ⊢
      omega
    · simp [isum, h] at hi ⊢
      omega

def mismatchCount (basis : List Nat) (active : Nat → Bool) : Nat :=
  (basis.filter (fun i => !active i)).length

theorem orthogonal_iff (basis : List Nat) (active : Nat → Bool) :
    mismatchCount basis active = 0 ↔ ∀ i ∈ basis, active i = true := by
  induction basis with
  | nil => simp [mismatchCount]
  | cons x xs ih =>
    cases h : active x <;> simp [mismatchCount, h] at ih ⊢ <;> omega

def hit (basis : List Nat) (active : Nat → Bool) : Int :=
  if mismatchCount basis active = 0 then 1 else 0

theorem signed_correction (F : List (List Nat)) (X : List (Nat → Bool))
    (coef : List Nat → Int) :
    isum X (fun x => isum F (fun w => coef w * hit w x)) =
    isum F (fun w => coef w * isum X (hit w)) := by
  rw [interchange]
  congr 1
  funext w
  exact sum_scale X (coef w) (hit w)

theorem rectangle_union (W : List Nat) (keyL keyR : Nat → Nat → Nat) (x y : Nat) :
    W.any (fun w => decide (keyL w x = keyR w y)) = true ↔
    ∃ w ∈ W, keyL w x = keyR w y := by
  simp [List.any_eq_true]

-- Units of n/84. M input exponent 49, H output exponent 77,
-- candidate E=83; rectangular shape (E-M,2M-E,M+H-E)=(34,15,43).
theorem exponent_certificate :
    (83 : Nat) - 49 = 34 ∧ 2*49 - 83 = 15 ∧ 49+77-83 = 43 ∧
    15 ≤ 34 ∧ 15 ≤ 43 ∧ 5*(34+43)+2*15 = 5*83 ∧ 83 < 84 := by decide

#print axioms repair
#print axioms signed_correction
#print axioms orthogonal_iff
#print axioms rectangle_union
#print axioms exponent_certificate
end FlatSparseRepair
