import URMDrainStepControl
import URMSieveLoopField

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
open Forest.Stream.Returns (Head getBit)

open Spindle (cells)

theorem Path.peak {x y : State} {j p : ℕ} (tr : Path x j p y)
    (stop : step y = none) (i : ℕ) : size (after i x) ≤ size y := by
  revert i
  revert stop
  induction tr with
  | nil =>
    intro stop i
    cases i <;> simp only [after,stop,le_refl]
  | cons go _ ih =>
    intro stop i
    cases i with
    | zero => exact (step_spec go).1.trans (ih stop 0)
    | succ i => simp only [after,go]; exact ih stop i

theorem close_room (l r t : Head) (i : ℕ) :
    size (after i (.first l r t)) ≤ cells l+cells r+cells t := by
  refine ((close_path l r t).peak rfl i).trans ?_
  rw [size,(Spindle.drain_eq l).2.2,(Spindle.drain_eq r).2.2,(Spindle.drain_eq t).2.2] <;> exact le_rfl

theorem drain_room (c : Bool) (l r t : Head) (i : ℕ) :
    size (after i (clearLeft c l r t)) ≤ cells l+cells r+cells t := by
  refine ((drain_path c l r t).peak rfl i).trans ?_
  rw [size,(Spindle.drain_eq l).2.2] <;> exact le_rfl

/-- Neither a new head for the difference nor an additional
scratch head is needed between subtraction and the last pop. -/
theorem compare_room (l r : Head) (k : List Bool) (i : ℕ) :
    size (after i (start l r k)) ≤ cells l+cells r+max k.length l.live.length := by
  have h := Sieve.room .subtract l r k true (2*l.live.length+2)
  rw [SerialPair.pair_path] at h
  refine ((compare_path l r k).peak rfl i).trans ?_
  rw [size,(Spindle.drain_eq (pairHeads .subtract l r k true).left).2.2]
  exact h

theorem difference_length (l r : Head) (k : List Bool) :
    (pairHeads .subtract l r k true).left.live.length = l.live.length := by
  let z := feed .subtract l r ⟨[],k⟩ true
  have idle : (pairHeads .subtract l r k true).temp.live = [] :=
    (Spindle.turn_eq z.temp z.left).1
  have a := Sieve.Loop.span_after .subtract (SerialPair.initial l r k true)
    (2*l.live.length+2)
  rw [SerialPair.pair_path] at a
  simpa only [Sieve.Loop.span,SerialPair.data,SerialPair.initial,idle,List.length_nil,
    add_zero] using a

/-- Underflow of a right pop saves two units but no actions.
The difference is discarded even when every bit is zero. -/
theorem compare_cost (l r : Head) (k : List Bool) :
    let z := run (start l r k) 0 0
    z.2.1 = 13*l.live.length+3 ∧
      z.2.2+2*(l.live.length-r.live.length) = 23*l.live.length+3 := by
  have h := SerialPair.pair_price .subtract l r k true
  simp only [pairFee,gates] at h
  simp only [run_compare,(Spindle.drain_eq (pairHeads .subtract l r k true).left).2.1,
    difference_length]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.Path.peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.close_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.drain_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.compare_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.difference_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.compare_cost
