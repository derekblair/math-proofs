import MathProofs.DyadicRank.StoredCutHost
import MathProofs.DyadicRank.ModularRank

/-! Scan directly in the chosen field. A nonzero pivot supplies
one outer product and reduces rank. A zero residual row contributes
no column to the strip, including in a rank-dropping characteristic. -/
noncomputable section
namespace DyadicRank.StoredFast
open Hier (Strip entry)
variable {V K : Type} [Field K] [DecidableEq K]

def fieldScan (cols : List V) : List V → Matrix V V K → Strip V K
  | [], _ => []
  | i :: rs, A =>
    match cols.find? (fun j => decide (A i j ≠ 0)) with
    | none => fieldScan cols rs A
    | some j =>
      (fun x => A x j, fun y => A i y / A i j) :: fieldScan cols rs (residual A i j)

theorem fieldScan_spec [Fintype V] (cols : List V) (hc : ∀ j, j ∈ cols)
    (rs : List V) (A : Matrix V V K) (hz : ∀ i, i ∉ rs → ∀ j, A i j = 0) :
    (fieldScan cols rs A).length ≤ A.rank ∧
      ∀ x y, entry (fieldScan cols rs A) x y = A x y := by
  induction rs generalizing A with
  | nil =>
    refine ⟨Nat.zero_le _,fun x y => ?_⟩
    simp [fieldScan,entry,hz x (by simp) y]
  | cons i rs ih =>
    rw [fieldScan]
    split
    next h =>
      apply ih
      intro k hk j
      by_cases he : k = i
      · subst k
        simpa using List.find?_eq_none.mp h j (hc j)
      · exact hz k (by simp [he,hk]) j
    next j h =>
      have hp : A i j ≠ 0 := by simpa using List.find?_some h
      have ht : ∀ k, k ∉ rs → ∀ l, residual A i j k l = 0 := by
        intro k hk l
        by_cases he : k = i
        · subst k
          exact pivot_zero hp l
        · have h₀ := hz k (by simp [he,hk])
          simp [residual,h₀]
      obtain ⟨hr,he⟩ := ih _ ht
      constructor
      · rw [List.length_cons]
        exact (Nat.succ_le_succ hr).trans (residual_rank_lt A hp)
      · intro x y
        have hs (a : (V → K) × (V → K)) (w : Strip V K) :
            entry (a :: w) x y = a.1 x * a.2 y + entry w x y := by simp [entry]
        rw [hs,he x y]
        simp [residual]

end DyadicRank.StoredFast
