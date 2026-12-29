import MathProofs.DyadicRank.StoredBuildStrip

/-! Shorter modular bases occupy the initial coordinates. Both
factors of every unused coordinate are literal zero. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula Tape.Ram
variable {n R : ℕ} {I K : Type} [CommRing K]

def pick : Col n I → ℕ → Row n I × Row n I
  | [], _ => (fun _ => .lit 0,fun _ => .lit 0)
  | a :: _, 0 => a
  | _ :: w, k+1 => pick w k

theorem pick_spec {c : Fin n → ℕ} {w : Col n I} (hc : ∀ x, 1 ≤ c x) (hw : Fits c w)
    (k : ℕ) (x : Fin n) :
    (SimpleFormula ((pick w k).1 x) ∧ ((pick w k).1 x).size ≤ c x) ∧
    (SimpleFormula ((pick w k).2 x) ∧ ((pick w k).2 x).size ≤ c x) := by
  induction w generalizing k with
  | nil => exact ⟨⟨Or.inl rfl,hc x⟩,Or.inl rfl,hc x⟩
  | cons a w ih =>
    cases k with
    | zero => exact hw a List.mem_cons_self x
    | succ k => exact ih (k := k) (fun u hu => hw u (List.mem_cons_of_mem _ hu))

theorem picked (v : I → K) (w : Col n I) (hw : w.length ≤ R) (x y : Fin n) :
    (∑ k : Fin R, value v ((pick w k.val).1 x) * value v ((pick w k.val).2 y)) =
      Hier.entry (readCols v w) x y := by
  induction R generalizing w with
  | zero =>
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    simp [he,Hier.entry,readCols]
  | succ R ih =>
    cases w with
    | nil => simp [pick,value,Hier.entry,readCols]
    | cons a w =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Fin.val_succ,pick,ih w (Nat.le_of_succ_le_succ hw)]
      simp only [readCols,Hier.entry,List.map_cons,List.sum_cons]

end DyadicRank.StoredBuild
