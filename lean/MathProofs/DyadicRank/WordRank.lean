import MathProofs.DyadicRank.WordField
import MathProofs.DyadicRank.ModularRank

/-! Row selection with no field-valued inputs to the elimination code.
At a successful pivot one inverse is shared across all residual entries.
The cost records ripple-adder columns and the budget for zero tests. -/
noncomputable section
namespace DyadicRank.Bits
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J] {p : ℕ} [hp : Fact p.Prime]

def words (A : Matrix I J (ZMod p)) : Matrix I J ℕ := A.map ZMod.val

def pivot (b p : ℕ) (A : Matrix I J ℕ) (i : I) (j : J) :=
  let t := reciprocal b p (A i j)
  let q := times b p t.1 b (p-1)
  let u := fun x y => cell b p (A x y) (A x j) (A i y) q.1
  (Matrix.of fun x y => (u x y).1, t.2 + q.2 + ∑ x, ∑ y, (u x y).2)

def pivotCost (b a d : ℕ) := (2*b+1)*productCost b + a*(d*cellCost b)

theorem pivot_spec (b : ℕ) (h : p ≤ 2^b) (A : Matrix I J (ZMod p)) (i : I) (j : J)
    (hx : A i j ≠ 0) :
    pivot b p (words A) i j =
      (words (DyadicRank.residual A i j), pivotCost b (Fintype.card I) (Fintype.card J)) := by
  have he : times b p ((A i j)⁻¹).val b (p-1) =
      (((A i j)⁻¹ * (-1)).val, productCost b) := by
    rw [← neg_one_word (p := p)]
    exact times_spec b h _ _
  simp only [pivot, words, map_apply, reciprocal_spec b h _ hx, he, cell_spec b h,
    sum_const, card_univ, smul_eq_mul]
  apply Prod.ext
  · ext x y
    simp only [of_apply, Matrix.map_apply, DyadicRank.residual]
    apply congrArg ZMod.val
    rw [div_eq_mul_inv]
    ring
  · simp only [pivotCost]
    ring

variable [DecidableEq I]

def eliminate (b p : ℕ) (cs : List J) :
    List I → Matrix I J ℕ → Finset I × ℕ
  | [], _ => (∅, 0)
  | i :: is, A =>
    let fee := b * cs.length
    match cs.find? (fun j => decide (A i j ≠ 0)) with
    | none =>
      let t := eliminate b p cs is A
      (t.1, fee+t.2)
    | some j =>
      let u := pivot b p A i j
      let t := eliminate b p cs is u.1
      (insert i t.1, fee+u.2+t.2)

theorem eliminate_spec (b : ℕ) (h : p ≤ 2^b) (cs : List J) (rs : List I)
    (A : Matrix I J (ZMod p)) :
    (eliminate b p cs rs (words A)).1 = Pivot.scan cs rs A ∧
    (eliminate b p cs rs (words A)).2 ≤
      rs.length * (b * cs.length + pivotCost b (Fintype.card I) (Fintype.card J)) := by
  induction rs generalizing A with
  | nil => simp [eliminate, Pivot.scan]
  | cons i is ih =>
    have e : (fun j => decide (words A i j ≠ 0)) = (fun j => decide (A i j ≠ 0)) := by
      funext j
      simp [words, ZMod.val_eq_zero]
    rw [eliminate, e, Pivot.scan, List.length_cons, Nat.succ_mul]
    cases he : cs.find? (fun j => decide (A i j ≠ 0)) with
    | none =>
      obtain ⟨ha,hb⟩ := ih A
      simp only [ha, true_and]
      omega
    | some j =>
      have hx : A i j ≠ 0 := by simpa using List.find?_some he
      obtain ⟨ha,hb⟩ := ih (DyadicRank.residual A i j)
      simp only [pivot_spec b h A _ _ hx, ha, true_and]
      omega

def select (b p : ℕ) (A : Matrix I J ℕ) := eliminate b p univ.toList univ.toList A

theorem select_spec (b : ℕ) (h : p ≤ 2^b) (A : Matrix I J (ZMod p)) :
    let s := select b p (words A)
    let a := Fintype.card I
    let d := Fintype.card J
    s.1 = Pivot.selectRows A ∧ s.1.card = A.rank ∧ s.2 ≤ a*(b*d+pivotCost b a d) := by
  obtain ⟨he,hw⟩ := eliminate_spec b h univ.toList univ.toList A
  rw [length_toList, length_toList, card_univ, card_univ] at hw
  exact ⟨he, (congrArg Finset.card he).trans (Pivot.selected A).1, hw⟩

end DyadicRank.Bits
