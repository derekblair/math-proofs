import MathProofs.DyadicRank.Bits

/-! Compare original column IDs by the carry of a single adder.
The empty width at order one still produces the right carry. -/
namespace DyadicRank.StoredStream
variable {n : ℕ}

def width (n : ℕ) := Nat.clog 2 n

def atMost (x y : Fin n) :=
  let h := width n
  let t := Bits.adc h y.val (2^h-1-x.val) 1
  (decide (2^h ≤ t.1),t.2)

theorem atMost_spec (x y : Fin n) : atMost x y = (decide (x ≤ y),width n) := by
  have h : n ≤ 2^width n := Nat.le_pow_clog (by decide) _
  have hx := x.isLt.trans_le h
  have hy := y.isLt.trans_le h
  dsimp only [atMost]
  rw [Bits.adc_spec (width n) y.val (2^width n-1-x.val) 1 hy (by omega) (by decide)]
  exact Prod.ext (decide_eq_decide.mpr (by change _ ↔ x.val ≤ y.val; omega)) rfl

def pick : List (Fin n) → Option (Fin n) × ℕ
  | [] => (none,0)
  | x::xs =>
    let a := pick xs
    match a.1 with
    | none => (some x,a.2)
    | some y =>
      let t := atMost x y
      (some (if t.1 then x else y),a.2+t.2)

theorem pick_spec (xs : List (Fin n)) :
    (pick xs).1 = xs.min? ∧ (pick xs).2 ≤ xs.length * width n := by
  induction xs with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons x xs ih =>
    rw [pick,List.min?_cons,List.length_cons,Nat.succ_mul]
    dsimp only
    rw [ih.1]
    cases xs.min? with
    | none => exact ⟨rfl,ih.2.trans (Nat.le_add_right _ _)⟩
    | some y =>
      simp only [atMost_spec,decide_eq_true_eq]
      exact ⟨congrArg some (min_def x y).symm,Nat.add_le_add_right ih.2 _⟩

end DyadicRank.StoredStream
