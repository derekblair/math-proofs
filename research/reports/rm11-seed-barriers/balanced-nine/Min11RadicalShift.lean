import Lean

namespace Min11RadicalShift

def total {α : Type} (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

theorem total_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change f a + total xs f = g a + total xs g
    rw [h, ih]

theorem total_neg {α : Type} (xs : List α) (f : α → Int) :
    total xs (fun x => -(f x)) = - total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    change -(f a) + total xs (fun x => -(f x)) = -(f a + total xs f)
    rw [ih]
    omega

theorem sum_perm {as bs : List Int} (hp : as.Perm bs) : as.sum = bs.sum := by
  induction hp with
  | nil => rfl
  | cons a h ih => simp [ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem total_shift {α : Type} (xs : List α) (f : α → Int)
    (s : α → α) (hs : (xs.map s).Perm xs) :
    total xs (fun x => f (s x)) = total xs f := by
  unfold total
  simpa only [List.map_map, Function.comp_def] using sum_perm (hs.map f)

/-- Reindexing a finite Walsh sum by a radical translation on its
wrong-parity half negates each summand, forcing the sum to vanish. -/
theorem wrong_half_vanishes {α : Type} (xs : List α) (f : α → Int)
    (s : α → α) (hs : (xs.map s).Perm xs)
    (hf : ∀ x, f (s x) = -(f x)) : total xs f = 0 := by
  have h₁ := total_shift xs f s hs
  have h₂ := total_congr xs (fun x => f (s x)) (fun x => -(f x)) hf
  rw [total_neg] at h₂
  omega

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_flip (a : Bool) : sign (xor a true) = -(sign a) := by
  cases a <;> decide

/-- The combined quadratic phase and linear character flips exactly
when the two shift phase bits differ. -/
theorem phase_flip (q c dq dc : Bool) (h : dq ≠ dc) :
    sign (xor (xor q dq) (xor c dc)) = -(sign (xor q c)) := by
  cases q <;> cases c <;> cases dq <;> cases dc <;> simp_all [sign] <;> decide

theorem character_wrong_half {α : Type} (xs : List α) (q c : α → Bool)
    (s : α → α) (hs : (xs.map s).Perm xs) (dq dc : Bool)
    (hq : ∀ x, q (s x) = xor (q x) dq)
    (hc : ∀ x, c (s x) = xor (c x) dc)
    (hd : dq ≠ dc) :
    total xs (fun x => sign (xor (q x) (c x))) = 0 := by
  apply wrong_half_vanishes xs _ s hs
  intro x
  rw [hq, hc]
  exact phase_flip (q x) (c x) dq dc hd

end Min11RadicalShift
#print axioms Min11RadicalShift.character_wrong_half
