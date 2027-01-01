import MathProofs.DyadicRank.StoredPivotColumn

/-! The row identifiers in the transcript span the original rows.
A column already passed stays zero under each row update. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Matrix Finset
open Pivot (space row_mem)
variable {I J K : Type} [Field K] [LinearOrder I] [LinearOrder J]
  [Fintype I] [Fintype J] [DecidableEq K]

def ids (w : List (Step I J K)) := (w.map Step.row).toFinset

omit [LinearOrder I] [LinearOrder J] [Fintype I] [Fintype J] [DecidableEq K] in
theorem clear_column {A : Matrix I J K} {i : I} {j : J} {js : List J}
    (hp : A i j ≠ 0) (hz : ∀ y, y ∉ j :: js → ∀ x, A x y = 0) :
    ∀ y, y ∉ js → ∀ x, residual A i j x y = 0 := by
  intro y hy x
  by_cases he : y = j
  · subst y
    simp [residual,div_self hp]
  · have h := hz y (by simp [he,hy])
    simp [residual,h]

set_option maxHeartbeats 800000 in
theorem scan_spec (R : I → Finset J) (js : List J) (P : Matrix I I K)
    (hz : ∀ y, y ∉ js → ∀ x, (P * mat K R) x y = 0) :
    (scan R js P).length ≤ (P * mat K R).rank ∧
    space (P * mat K R) ≤ space (Pivot.rows (P * mat K R) (ids (scan R js P))) := by
  induction js generalizing P with
  | nil =>
    have he : P * mat K R = 0 := by ext i j; exact hz j (by simp) i
    rw [he]
    refine ⟨Nat.zero_le _,Submodule.span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    exact Submodule.zero_mem _
  | cons j js ih =>
    simp only [scan]
    split
    next h =>
      apply ih
      intro y hy x
      by_cases he : y = j
      · subst y
        simpa [sample_eq] using List.find?_eq_none.mp h x (by simp)
      · exact hz y (by simp [he,hy]) x
    next i h =>
      let A := P * mat K R
      let B := residual A i j
      let Q := update P (sample R P j) (fun k => P i k / sample R P j i)
      have hp : A i j ≠ 0 := by simpa [sample_eq,A] using List.find?_some h
      have hb : Q * mat K R = B := update_eq R P i j
      have ht := ih Q (by rw [hb]; exact clear_column hp hz)
      rw [hb] at ht
      let t := ids (scan R js Q)
      have e (k : I) : B.row k = A.row k - (A k j / A i j) • A.row i := by
        funext l
        change A k l - A k j * (A i l / A i j) = A k l - A k j / A i j * A i l
        ring
      refine ⟨(Nat.succ_le_succ ht.1).trans (residual_rank_lt A hp),?_⟩
      let S := space (Pivot.rows A (insert i t))
      have hi : A.row i ∈ S := row_mem A _ (mem_insert_self _ _)
      have hm : space (Pivot.rows B t) ≤ S := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k,rfl⟩
        change B.row k.val ∈ S
        rw [e]
        exact S.sub_mem (row_mem A _ (mem_insert_of_mem k.property)) (S.smul_mem _ hi)
      rw [ids,List.map_cons,List.toFinset_cons]
      change space A ≤ S
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      have hk : B.row k ∈ S := hm (ht.2 (Submodule.subset_span ⟨k,rfl⟩))
      rw [e] at hk
      exact (S.sub_mem_iff_left (S.smul_mem (A k j / A i j) hi)).mp hk

end DyadicRank.StoredPivot
