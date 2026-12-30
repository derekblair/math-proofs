import MathProofs.DyadicRank.MomentChoiceRun

/-! The probe on an exact fit already pays for the entire request.
Use such a tape only in the proof to obtain a uniform capacity bound. -/
noncomputable section
namespace DyadicRank.MomentChoice
open Batch (bits)
open MomentLocal (reduced)
open MomentWire (Cells port probe probe_eq)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p : ℕ}

theorem probe_le (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) :
    (probe (request o N M p) s).2 ≤ (branch o N M w s).2 := by
  by_cases h : (survey o N p).1 = true
  · simp only [branch,request,work,ite_eq_left h,max_eq_right (Nat.zero_le (port n M p))]
    dsimp only [walk]
    split
    · exact Nat.le_add_right _ _
    · exact le_rfl
  · simp only [branch,request,work,ite_eq_right h]
    dsimp only [MomentReuse.run]
    split
    · exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

def demand (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) :=
  request o (reduced N M w) M p

theorem space_le (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (hp : 0 < p) :
    3*demand o N M w+1 ≤ units o N M w * totalRate (bits n) (bits M) p := by
  let s : Cells := List.replicate (demand o N M w) (Arena.narrow 1 0)
  have ht : s.length = demand o N M w := by simp [s]
  have hl := probe_le o (reduced N M w) M w s
  rw [(probe_eq _ _).2,ht,demand,min_self] at hl
  have hc := (run_spec o N hn M w hm hw hp s).2
  rw [run_eq o N w hw s] at hc
  exact (hl.trans (Nat.le_add_left _ _)).trans hc

end DyadicRank.MomentChoice
