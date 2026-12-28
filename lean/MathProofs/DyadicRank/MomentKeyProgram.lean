import MathProofs.DyadicRank.MomentKeyCorrect
import MathProofs.DyadicRank.MomentKeyEvents

/-! The actual program carries IDs until each candidate vertex is
known. No ordering assumption on the finite sums enters the proof. -/
noncomputable section
namespace DyadicRank.MomentKey
open Sieve.Pinned
open MomentShore (need)
open Route (Input)
open Finset
variable {n : ℕ} (o : Order (Fin n)) (N : Input n) (p : ℕ)

def program : Ticket (Role p × Fin n) :=
  if n = 0 then ⟨.lit 0,1⟩ else
    draw (need p) (plan (depth o) o.vertices (books o N)).1 univ []

theorem program_same {R : Type} [CommRing R] (z : Role p × Fin n → R) :
    Same z (program o N p) (MomentShore.program o N p) := by
  rw [program,MomentShore.program]
  by_cases hn : n = 0
  · rw [ite_eq_left hn,ite_eq_left hn]
    exact ⟨rfl,rfl⟩
  rw [ite_eq_right hn,ite_eq_right hn]
  exact draw_correct N (need p) (no_loops p) z (depth o) o.vertices (books o N)
    univ [] (fun _ _ => True)
    (ready o N) o.nodup (fun _ _ _ => Iff.rfl)

theorem agrees : MomentSingle.Agrees (program o N p).expr N := by
  intro R _ z
  exact (program_same o N p z).2.trans (MomentShore.program_agrees o N p R z)

theorem length_eq : (program o N p).expr.size = (MomentShore.program o N p).size :=
  (program_same o N p (fun _ => (0:ℤ))).1

theorem simple : Tape.Ram.SimpleFormula (program o N p).expr := by
  unfold program
  split
  · exact Or.inl rfl
  · exact draw_simple _ _ _ _

theorem peak_le : (program o N p).expr.peak ≤ 3*depth o+2 := by
  unfold program
  split
  · exact Nat.zero_le _
  · exact draw_peak _ _ _ _ _ _

theorem events_le : (program o N p).events ≤ (program o N p).expr.size*(Batch.bits n+1) := by
  unfold program
  split
  · change 1 ≤ 1*(Batch.bits n+1)
    rw [Nat.one_mul]
    exact Nat.succ_pos _
  · exact draw_budget (need p) (depth o) o.vertices (books o N) univ []
      (by rw [List.length_nil,Nat.zero_add]; exact MomentLevel.level_le o)

end DyadicRank.MomentKey
