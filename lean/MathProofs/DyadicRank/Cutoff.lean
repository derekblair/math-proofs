import MathProofs.DyadicRank.Binary
import MathProofs.DyadicRank.RowScan

/-! Stop the binary pivot scan before accepting a row that would
overflow a Walsh table. The scan uses full residuals here. Its sparse
implementation and bit costs are separate obligations. -/
noncomputable section
namespace DyadicRank.Binary
open Finset Matrix Pivot
variable {I J : Type} [DecidableEq I]

def early (cs : List J) : List I → Matrix I J Bit → ℕ → Option (Finset I)
  | [], _, _ => some ∅
  | i :: is, A, t =>
    match cs.find? (fun j => decide (A i j ≠ 0)) with
    | none => early cs is A t
    | some j =>
      match t with
      | 0 => none
      | t+1 => (early cs is (residual A i j) t).map (insert i)

theorem scan_mem (cs : List J) (rs : List I) (A : Matrix I J Bit) (x : I)
    (h : x ∈ scan cs rs A) : x ∈ rs := by
  induction rs generalizing A with
  | nil => simp [scan] at h
  | cons i is ih =>
    rw [scan] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · rcases mem_insert.mp h with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

theorem early_spec (cs : List J) (rs : List I) (hr : rs.Nodup) (A : Matrix I J Bit) (t : ℕ) :
    early cs rs A t = if (scan cs rs A).card ≤ t then some (scan cs rs A) else none := by
  induction rs generalizing A t with
  | nil => simp [early, scan]
  | cons i is ih =>
    obtain ⟨hm,hn⟩ := List.nodup_cons.mp hr
    rw [early, scan]
    cases e : cs.find? (fun j => decide (A i j ≠ 0)) with
    | none => exact ih hn A t
    | some j =>
      have h : i ∉ scan cs is (residual A i j) := fun he => hm (scan_mem _ _ _ _ he)
      cases t with
      | zero => simp [card_insert_of_notMem h]
      | succ t =>
        simp only [ih hn, card_insert_of_notMem h, Nat.succ_le_succ_iff]
        split <;> rfl

variable [Fintype I] [Fintype J]

def capped (A : Matrix I J Bit) (s : ℕ) :=
  early univ.toList univ.toList A (Nat.log 2 (s^2))

theorem capped_spec (A : Matrix I J Bit) (s : ℕ) (hs : 0 < s) :
    capped A s = if 2^A.rank ≤ s^2 then some (selectRows A) else none := by
  rw [capped, early_spec _ _ (nodup_toList _)]
  rw [← selectRows, (selected A).1]
  simp only [Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (by positivity : s^2 ≠ 0)]

theorem retained (A : Matrix I J Bit) (s : ℕ) (hs : 0 < s)
    (u : Finset I) (hu : capped A s = some u) :
    2^u.card ≤ s^2 ∧ u.card = A.rank ∧ (Pivot.rows A u).rank = A.rank := by
  rw [capped_spec A s hs] at hu
  split at hu
  · cases hu
    exact ⟨by rwa [(selected A).1], selected A⟩
  · contradiction

end DyadicRank.Binary
