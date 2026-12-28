import MathProofs.DyadicRank.MomentFloorPair

/-! No hypotheses on leaf masks, cut ranks, or order are necessary
for the lower estimate. The active set must be nonempty. -/
noncomputable section
namespace DyadicRank.MomentFloor
open Finset Tape.Formula
open MomentLocal (mass mass_mono letters root stretch)
open MomentShore (build)
open Sieve.Pinned (Role)
variable {I V : Type} [DecidableEq I] [Fintype I] [DecidableEq V]

set_option maxHeartbeats 1200000 in
theorem build_lower (N : V → List V) (E : I → I → Prop) (d : ℕ) (vs : List V)
    (A : Finset I) (M : I → V → Prop) (ha : A ≠ ∅) :
    mass N d vs A.card ≤ (build N E d vs A M).size := by
  induction d generalizing vs A M with
  | zero => exact MomentKey.size_one _
  | succ d ih =>
    rw [mass,build,ite_eq_right ha,size_gather]
    refine lower_sum ha (letters N vs) (mass N d (left vs)) (mass N d (right vs))
      (fun _ _ h => mass_mono _ _ _ h) (fun _ _ h => mass_mono _ _ _ h) _ ?_ ?_
    · intro B hb hn
      rw [← split_count N vs hb]
      refine repeat_le _ _ _ fun u => ?_
      rw [size]
      exact (ih (left vs) B _ hn).trans ((Nat.le_add_right _ _).trans (Nat.le_succ _))
    · intro B hb hn
      rw [← split_count N vs hb]
      refine repeat_le _ _ _ fun u => ?_
      rw [size]
      exact (ih (right vs) (A \ B) _ hn).trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))

variable {n : ℕ}

theorem program_lower (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) :
    root o N p ≤ (MomentShore.program o N p).size := by
  rw [root,MomentShore.program]
  split
  next h =>
    have hd : depth o = 0 := Nat.eq_zero_of_le_zero
      (Nat.clog_le_of_le_pow (show o.vertices.length ≤ 2^0 by rw [Arena.length_eq,h]; decide))
    rw [hd,mass,size]
  · have ha : (univ : Finset (Role p)) ≠ ∅ :=
      nonempty_iff_ne_empty.mp ⟨.inl false,mem_univ _⟩
    unfold MomentShore.formula
    simpa only [card_univ,Role,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin] using
      build_lower N (MomentShore.need p) (depth o) o.vertices univ (fun _ _ => True) ha

theorem sandwich (o : Order (Fin n)) (N : Route.Input n) (p : ℕ) :
    let L := MomentWire.length o N p
    root o N p ≤ L ∧ L ≤ root o N p * stretch (Batch.bits n) p := by
  dsimp only
  rw [MomentWire.length_eq,MomentKey.length_eq]
  exact ⟨program_lower o N p,MomentLocal.program_size o N p⟩

end DyadicRank.MomentFloor
