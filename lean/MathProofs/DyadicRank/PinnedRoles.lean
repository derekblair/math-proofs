import MathProofs.DyadicRank.SieveRadius

/-! A literal profile for a signed, labeled two-shore injection.
Pinning keeps the selected weight in the product, including when
it is zero. Only one input row changes and its bound is unchanged. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Finset
open scoped Classical
variable {n p M : ℕ}

/-- The two endpoints in order, and one role for each middle vertex. -/
abbrev Role (p : ℕ) := Bool ⊕ Fin p
abbrev Rows (n p : ℕ) := Role p → Weight (Fin n)

def imageOf (x y : Fin n) (f : Fin p → Fin n) : Role p → Fin n
  | .inl false => x
  | .inl true => y
  | .inr i => f i

def pin (w : Rows n p) (s : Role p) (a : Fin n) : Rows n p :=
  fun j x => if j = s then (if x = a then w j x else 0) else w j x

theorem small_pin {w : Rows n p} (hw : ∀ j, small M (w j)) (s : Role p) (a : Fin n) :
    ∀ j, small M (pin w s a j) := by
  intro j x
  unfold pin
  split_ifs <;> first | exact hw j x | simp

def monomial (w : Rows n p) (x y : Fin n) (f : Fin p → Fin n) :=
  w (.inl false) x * w (.inl true) y * ∏ i, w (.inr i) (f i)

theorem pin_monomial (w : Rows n p) (s : Role p) (a x y : Fin n) (f : Fin p → Fin n) :
    monomial (pin w s a) x y f =
      if imageOf x y f s = a then monomial w x y f else 0 := by
  cases s with
  | inl j =>
    cases j <;> simp [monomial,pin,imageOf,ite_mul,mul_ite]
  | inr i =>
    by_cases hi : f i = a
    · have he (j : Fin p) : pin w (.inr i) a (.inr j) (f j) = w (.inr j) (f j) := by
        by_cases hj : j = i
        · subst j
          simp [pin,hi]
        · simp [pin,hj]
      have hl := show pin w (.inr i) a (.inl false) x = w (.inl false) x by simp [pin]
      have hr := show pin w (.inr i) a (.inl true) y = w (.inl true) y by simp [pin]
      simp only [monomial,he,hl,hr,imageOf,ite_eq_left hi]
    · have hz : (∏ j, pin w (.inr i) a (.inr j) (f j)) = 0 :=
        prod_eq_zero (mem_univ i) (by simp [pin,hi])
      simp only [monomial,hz,mul_zero,imageOf,ite_eq_right hi]

def summand (N : Fin n → List (Fin n)) (w : Rows n p) (x y : Fin n) (f : Fin p → Fin n) :=
  if x ≠ y then
    if Function.Injective f ∧ ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i)
    then monomial w x y f else 0
  else 0

/-- A specification by literal assignments, independent of the sieve. -/
def entry (N : Fin n → List (Fin n)) (w : Rows n p) (s : Role p) (a : Fin n) :=
  ∑ x, ∑ y, ∑ f : Fin p → Fin n, if imageOf x y f s = a then summand N w x y f else 0

theorem entry_zero (N : Fin n → List (Fin n)) (w : Rows n p) (s : Role p) (a : Fin n)
    (hz : w s a = 0) : entry N w s a = 0 := by
  unfold entry
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun f _ => ?_
  split
  · rename_i hi
    have hv : w s (imageOf x y f s) = 0 := (congrArg (w s) hi).trans hz
    have he : monomial w x y f = 0 := by
      cases s with
      | inl j =>
        cases j <;> simp only [imageOf] at hv <;> simp [monomial,hv]
      | inr i =>
        have hm : (∏ j, w (.inr j) (f j)) = 0 := prod_eq_zero (mem_univ i) hv
        rw [monomial,hm,mul_zero]
    simp [summand,he]
  · rfl

def total (N : Fin n → List (Fin n)) (w : Rows n p) :=
  WordSieve.target N (w (.inl false)) (w (.inl true)) (fun i => w (.inr i))

theorem expand (o : Order (Fin n)) (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) :
    total N w = ∑ x, ∑ y, ∑ f : Fin p → Fin n, summand N w x y f := by
  have hl := hw (.inl false)
  have hr := hw (.inl true)
  have hi := fun i : Fin p => hw (.inr i)
  rw [total,WordSieve.target_eq o N 0 M _ _ _ hm hl hr hi,
    literal o N hn 0 M _ _ _ hm hl hr hi]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hxy : x ≠ y
  · simp only [summand,monomial,ite_eq_left hxy,mul_sum,mul_ite,mul_zero]
  · simp [summand,hxy]

theorem pin_eq (o : Order (Fin n)) (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (s : Role p) (a : Fin n) :
    total N (pin w s a) = entry N w s a := by
  rw [expand o N hn _ hm (small_pin hw s a),entry]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun f _ => ?_
  unfold summand
  rw [pin_monomial]
  split_ifs <;> rfl

theorem sum_entry (o : Order (Fin n)) (N : Fin n → List (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (s : Role p) :
    ∑ a, entry N w s a = total N w := by
  rw [expand o N hn _ hm hw]
  unfold entry
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp

end DyadicRank.Sieve.Pinned
