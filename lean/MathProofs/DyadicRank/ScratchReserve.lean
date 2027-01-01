import MathProofs.DyadicRank.ScratchSweep
import MathProofs.DyadicRank.ScratchTraffic

/-! Allocate once after the sizing pass. A nonempty vertex type
supplies both initial values. The empty type requires no values.
The arity-zero path bypasses both sizing and allocation. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Arena (Word)
open Neighbor (Index beginRun vertices)
open Route (Input)
open Packed (Builder headWidth)
variable {n p L : ℕ}

def reserve (n : ℕ) (b : Word (headWidth n)) : Store n :=
  if h : 0 < n then
    let x : Fin n := ⟨0,h⟩
    ⟨Array.replicate b.val (Linked.node x 0),Array.replicate (clip n b).val x⟩
  else ⟨#[],#[]⟩

theorem reserve_spec (N : Input n) (hp : p ≠ 0) :
    let b := survey (padded N p)
    Sized (reserve n b) b := by
  by_cases h : 0 < n
  · simp [Sized,reserve,h]
  · have hz : (survey (padded N p)).val = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (survey_iff N hp 0).mpr
      exact fun x => (h ((Nat.zero_le _).trans_lt x.isLt)).elim
    simp [Sized,reserve,h,clip_spec,hz]

def run (a : Index n) (p fixed stride : ℕ) (w : Builder n L) (s : Store n) :=
  vertices (step a p fixed stride) (State.mk s (beginRun p w))

theorem run_spec (N : Input n) (hp : p ≠ 0) (fixed stride : ℕ) (w : Builder n L)
    {s : Store n} (hs : Sized s (survey (padded N p))) :
    let a := padded N p
    let z := run a p fixed stride w s
    Ready a z ∧ z.run = Neighbor.sweep a p fixed stride w := by
  have hb : Linked.Blank n (beginRun p w).sink.heads := by
    simp only [beginRun,ite_eq_right hp]
    exact Linked.blank_start n
  simp only [run,Neighbor.sweep,Neighbor.vertices_spec]
  exact loop_spec N hp fixed stride (State.mk s (beginRun p w)) (List.finRange n) ⟨hs,hb⟩

def sweep (a : Index n) (p fixed stride : ℕ) (w : Builder n L) :=
  if p = 0 then (Neighbor.sweep a p fixed stride w,0,0) else
    let t := counted a
    let z := run a p fixed stride w (reserve n t.1)
    (z.run,t.1.val,t.2)

def slots (N : Input n) (p : ℕ) :=
  if p = 0 then 0 else (survey (padded N p)).val

theorem sweep_eq (N : Input n) (p fixed stride : ℕ) (w : Builder n L) :
    sweep (padded N p) p fixed stride w =
      (Neighbor.sweep (padded N p) p fixed stride w,slots N p,
        if p = 0 then 0 else Linked.arcs N) := by
  by_cases hp : p = 0
  · simp only [sweep,slots,ite_eq_left hp]
  · have he := (run_spec N hp fixed stride w (reserve_spec N hp)).2
    simp only [sweep,slots,ite_eq_right hp,counted_spec N hp,he]

end DyadicRank.Sieve.Pinned.Discovery.Scratch
