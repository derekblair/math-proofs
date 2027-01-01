import MathProofs.DyadicRank.MomentShoreProgram

/-! The running sum is always the left argument. The scratch index
grows by at most one for an entire sum, regardless of its fanout. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Tape (Formula)
open Tape.Formula (peak_gather)
open MomentShore (tip build program)
variable {I V : Type} [DecidableEq I]
variable (N : V → List V) (E : I → I → Prop)

theorem tip_peak (s : Finset V) (A : Finset I) (M : I → V → Prop) :
    (tip N E s A M).peak ≤ 2 := by
  unfold tip
  split
  · exact Nat.zero_le _
  split
  · refine peak_gather _ _ 1 fun _ => ?_
    exact peak_gather _ _ 0 (fun _ => le_rfl)
  · exact Nat.zero_le _

theorem product_peak {J : Type} {a b : Formula J} {k : ℕ}
    (ha : a.peak ≤ k) (hb : b.peak ≤ k) :
    (Formula.node true a b).peak ≤ k+1 :=
  max_le (ha.trans (Nat.le_succ _)) (Nat.succ_le_succ hb)

theorem build_peak [Fintype I] [DecidableEq V] (d : ℕ) (vs : List V)
    (A : Finset I) (M : I → V → Prop) :
    (build N E d vs A M).peak ≤ 3*d+2 := by
  induction d generalizing vs A M with
  | zero => exact tip_peak _ _ _ _ _
  | succ d ih =>
    rw [build]
    split
    · exact Nat.zero_le _
    · rw [show 3*(d+1)+2 = 3*d+2+1+1+1 by omega]
      refine peak_gather _ _ _ fun _ => ?_
      refine peak_gather _ _ _ fun _ => ?_
      exact product_peak (ih _ _ _) (ih _ _ _)

theorem program_peak {n : ℕ} (o : Order (Fin n)) (D : Route.Input n) (p : ℕ) :
    (program o D p).peak ≤ 3*depth o+2 := by
  unfold program
  split
  · exact Nat.zero_le _
  · exact build_peak _ _ _ _ _ _

end DyadicRank.MomentEmit
