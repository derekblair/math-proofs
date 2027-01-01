import HasseSlotLoop

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- One scalar call followed by all initial cells. The same child code runs
at every call. Result stacks may vary between consecutive calls. -/
def schedule (child : Flow Reg) : Flow Reg :=
  .seq child (shiftSweep (slotLoop child))

def parent {M : ℕ} (m : Fin M → ℕ) (hist old : List Bool) (s : Store Reg) :=
  slotState (s[work 21 ↦ old]) M (List.ofFn m) hist 0

noncomputable def cellBase {r : ℕ} (M w : ℕ) (p : Alphabet r → ℤ) (j : ℕ) (s : Store Reg) :=
  parked (shifted s w p (roundOffset M r j)) (tuple M r j)

theorem cellBase_parent {M r : ℕ} (m : Fin M → ℕ) (hist old : List Bool)
    (w : ℕ) (p : Alphabet r → ℤ) (j : ℕ) (s : Store Reg) :
    cellBase M w p j (parent m hist old s) = parent m hist old (cellBase M w p j s) := by
  funext x
  by_cases h : x = work 19
  · subst x; rfl
  by_cases h0 : x = work 0
  · subst x; rfl
  simp [cellBase,parent,slotState,parked,shifted,Function.update_apply,h,h0]

theorem schedule_runs {M r c w : ℕ} {body : Flow Reg} (p : Alphabet r → ℤ)
    (m : Fin M → ℕ) (hist old : List Bool) (s : Store Reg)
    (v : ℕ → Store Reg) (u : ℕ → ℕ → Store Reg)
    (scalar : RunsLE body (parent m hist old s) (parent m hist old (v 0)) c)
    (ready : ∀ j ≤ (M+1)^r, SweepReady M r (parent m hist old (v j)))
    (clean : ∀ j ≤ (M+1)^r, offsetState (parent m hist old (v j)) (w+1)
      List.nil List.nil List.nil = parent m hist old (v j))
    (target : ∀ j ≤ (M+1)^r, v j (work 0) = Child.packed (w+1) r p)
    (start : ∀ j < (M+1)^r, u j 0 = v j)
    (finish : ∀ j < (M+1)^r, u j M = v (j+1))
    (cell : ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M →
      ∀ i < M, ∀ k : Fin M, k.val = M-(i+1) →
      let frame := fun a => slotState (counter (cellBase M w p j (u j a)) k.val old) M
        (List.ofFn (VertexCoverMoments.bump m k)) (ulist (List.ofFn m) ++ hist) 0
      RunsLE body (frame i) (frame (i+1)) c)
    (skip : ∀ j < (M+1)^r, ¬ deg (roundOffset M r j) ≤ M → v (j+1) = v j) :
    RunsLE (schedule body) (parent m hist old s) (parent m hist old (v ((M+1)^r)))
      (c + sweepTime M r (callTime w M r (slotTime M (List.ofFn m).sum c))) := by
  refine scalar.seq (shiftSweep_runs p (fun j => parent m hist old (v j)) ready clean
    (fun j hj => target j hj) ?_ (fun j hj hd => congrArg _ (skip j hj hd)))
  intro j hj hd
  have h := slotLoop_runs m hist old (fun i => cellBase M w p j (u j i)) (cell j hj hd)
  refine h.congr ?_ ?_ le_rfl
  · change parent m hist old (cellBase M w p j (u j 0)) = _
    rw [start j hj]
    exact (cellBase_parent m hist old w p j (v j)).symm
  · change parent m hist old (cellBase M w p j (u j M)) = _
    rw [finish j hj]
    exact (cellBase_parent m hist old w p j (v (j+1))).symm

end HasseCounting.Stack.SampleSweep
