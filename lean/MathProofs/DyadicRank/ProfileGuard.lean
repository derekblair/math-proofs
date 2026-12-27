import MathProofs.DyadicRank.JointSupport

/-! Reject impossible injections before opening the host. Use the same
carry bits as activePins. The shape comparison is a constant of the
layout. Only the Boolean gates and final branch are charged here. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve Finset
open Sieve.Pinned (Rows Role)
variable {n p M : ℕ}

private def rowOr (flag : Fin n → Bool) : List (Fin n) → Bool × ℕ
  | [] => (false,0)
  | x::xs =>
    let t := rowOr flag xs
    (flag x || t.1,t.2+1)

private theorem rowOr_fee (flag : Fin n → Bool) (xs : List (Fin n)) :
    (rowOr flag xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (· + 1) ih

private theorem rowOr_iff (flag : Fin n → Bool) (xs : List (Fin n)) :
    (rowOr flag xs).1 = true ↔ ∃ x ∈ xs, flag x = true := by
  induction xs with
  | nil => simp [rowOr]
  | cons x xs ih =>
    simp only [rowOr,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨y,hy,h⟩)
      · exact ⟨x,List.mem_cons_self,h⟩
      · exact ⟨y,List.mem_cons_of_mem _ hy,h⟩
    · rintro ⟨y,hy,h⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Or.inl h
      · exact Or.inr ⟨_,hy,h⟩

private def allRows (flag : Role p → Fin n → Bool) : List (Role p) → Bool × ℕ
  | [] => (decide (2+p ≤ n),0)
  | j::js =>
    let a := rowOr (flag j) univ.toList
    let t := allRows flag js
    (a.1 && t.1,t.2+(a.2+1))

private theorem allRows_fee (flag : Role p → Fin n → Bool) (js : List (Role p)) :
    (allRows flag js).2 = js.length*(n+1) := by
  induction js with
  | nil => exact (Nat.zero_mul _).symm
  | cons j js ih =>
    simp only [allRows,ih,rowOr_fee,length_toList,card_univ,Fintype.card_fin,
      List.length_cons,Nat.succ_mul]

private theorem allRows_iff (flag : Role p → Fin n → Bool) (js : List (Role p)) :
    (allRows flag js).1 = true ↔ 2+p ≤ n ∧ ∀ j ∈ js, ∃ x, flag j x = true := by
  induction js with
  | nil => simp [allRows]
  | cons j js ih =>
    simp only [allRows,Bool.and_eq_true,rowOr_iff,mem_toList,mem_univ,true_and,ih]
    constructor
    · rintro ⟨hj,hsize,ht⟩
      refine ⟨hsize,fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl|hi
      · exact hj
      · exact ht i hi
    · rintro ⟨hsize,h⟩
      exact ⟨h j List.mem_cons_self,hsize,fun i hi => h i (List.mem_cons_of_mem _ hi)⟩

def profileGuard (M : ℕ) (w : Rows n p) : Bool × ℕ :=
  let t := allRows (fun j x => (probeWeight M (w j x)).1) univ.toList
  (t.1,t.2+1)

def guardFee (n p : ℕ) := (2+p)*(n+1)+1

theorem profileGuard_fee (M : ℕ) (w : Rows n p) :
    (profileGuard M w).2 = guardFee n p := by
  simp only [profileGuard,guardFee,allRows_fee,length_toList,card_univ,Role,
    Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]

theorem profileGuard_iff {w : Rows n p} (hw : ∀ j, small M (w j)) :
    (profileGuard M w).1 = true ↔ 2+p ≤ n ∧ ∀ j, ∃ x, w j x ≠ 0 := by
  have e (j : Role p) (x : Fin n) := probeWeight_eq (hw j x)
  simp only [profileGuard,allRows_iff,mem_toList,mem_univ,true_implies,e,decide_eq_true_eq]

private theorem roles_fit {x y : Fin n} {f : Fin p → Fin n} (hxy : x ≠ y)
    (hf : Function.Injective f) (h : ∀ i, f i ≠ x ∧ f i ≠ y) : 2+p ≤ n := by
  have hi : Function.Injective (Pinned.imageOf x y f) := by
    rintro (a|i) (b|j) he
    · cases a <;> cases b
      · rfl
      · exact (hxy he).elim
      · exact (hxy he.symm).elim
      · rfl
    · cases a
      · exact ((h j).1 he.symm).elim
      · exact ((h j).2 he.symm).elim
    · cases b
      · exact ((h i).1 he).elim
      · exact ((h i).2 he).elim
    · exact congrArg Sum.inr (hf he)
  simpa only [Role,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective _ hi

private theorem nonzero_rows {w : Rows n p} {x y : Fin n} {f : Fin p → Fin n}
    (hm : Pinned.monomial w x y f ≠ 0) : ∀ j, ∃ a, w j a ≠ 0 := by
  intro j
  refine ⟨Pinned.imageOf x y f j,fun hz => hm ?_⟩
  cases j with
  | inl b =>
    cases b <;> simp only [Pinned.imageOf] at hz <;> simp [Pinned.monomial,hz]
  | inr i =>
    have he : (∏ j, w (.inr j) (f j)) = 0 := prod_eq_zero (mem_univ i) hz
    rw [Pinned.monomial,he,mul_zero]

/-- A rejected input has no nonzero summand at any pin. This test
does not infer anything from cancellation in the signed total. -/
theorem guard_zero (N : Input n) {w : Rows n p} (hw : ∀ j, small M (w j))
    (h : (profileGuard M w).1 ≠ true) (j : Coordinate n p) :
    Pinned.entry N w j.1 j.2 = 0 := by
  unfold Pinned.entry
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun f _ => ?_
  split
  · unfold Pinned.summand
    split
    · rename_i hxy
      split
      · rename_i hf
        by_contra hm
        exact h ((profileGuard_iff hw).mpr
          ⟨roles_fit hxy hf.1 (fun i => ⟨(hf.2 i).1,(hf.2 i).2.1⟩),nonzero_rows hm⟩)
      · rfl
    · rfl
  · rfl

end DyadicRank.Cache.Slots.Deferred.Direct
