import MathProofs.DyadicRank.StoredPivotTree
import MathProofs.DyadicRank.StoredPivotInterpolate

/-! A rectangular factorization with no supplied rank, inverse or
pivot order. Rows in the right factor are input rows. The final
transcript is shared by all rows on the left. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Matrix Finset
variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J]

def order (I : Type) [LinearOrder I] [Fintype I] := (univ : Finset I).sort (· ≤ ·)

theorem ordered (I : Type) [LinearOrder I] [Fintype I] :
    (order I).toFinset = univ := by ext i; simp [order]

theorem order_length (I : Type) [LinearOrder I] [Fintype I] :
    (order I).length = Fintype.card I := by rw [order,length_sort,card_univ]

def plan (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) :=
  tree K R (Nat.clog 2 (Fintype.card I)) (order I)

def project (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) (s : Finset I) :
    Matrix I s K :=
  let T := fun i : s => R i.val
  let w := run K T
  Matrix.of fun x => replay (mat K T) ((mat K R).row x) w 0

theorem factor (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) :
    let s := (plan K R).ids
    s.card ≤ (mat K R).rank ∧ project K R s * Pivot.rows (mat K R) s = mat K R := by
  intro s
  obtain ⟨_,hc,he⟩ := tree_spec K R (Nat.clog 2 (Fintype.card I)) (order I)
  rw [ordered] at he
  refine ⟨hc,?_⟩
  ext x y
  exact interpolate_spec (fun i : s => R i.val) ((mat K R).row x)
    (he (Pivot.row_mem (mat K R) univ (mem_univ x))) y

end DyadicRank.StoredPivot
