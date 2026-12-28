import URMHeadRead
import URMHeadMux

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing
variable {α : Type} {n m d : ℕ}

/-- One lock for the whole pass. A later set bit still visits its
record and runs the switch. No pending stack of cells or selectors. -/
def sweepFrom (p : Layout α d) (offer : α → Cell n m) :
    (k : ℕ) → Bus k → Cell n m → Bool → Cursor → Cell n m × Cursor
  | 0, _, acc, _, h => (acc,h)
  | k+1, a, acc, held, h =>
    let x := draw d h
    let y := switch (a 0 && !held) (offer (p.parse x.1)) acc
    sweepFrom p offer k (fun i => a i.succ) y.value (held || a 0) x.2

theorem first_set (p : Layout α d) (offer : α → Cell n m)
    (k : ℕ) (a : Bus k) (acc : Cell n m) (held : Bool) (h : Cursor) :
    (sweepFrom p offer k a acc held h).1 =
      if held then acc else (sweep p offer acc k a h.src).out.value := by
  induction k generalizing acc held h with
  | zero => cases held <;> rfl
  | succ k ih =>
    obtain ⟨bits,rest,_,_⟩ := draw_spec d h
    cases held <;> cases flag : a 0 <;>
      simp [sweepFrom,ih,switch_eq,blend_value,sweep,fetch,bits,rest,flag]

theorem sweep_space (p : Layout α d) (offer : α → Cell n m)
    (k : ℕ) (a : Bus k) (acc : Cell n m) (held : Bool) (h : Cursor) :
    let z := (sweepFrom p offer k a acc held h).2
    contents z = contents h ∧ z.saved.length ≤ h.saved.length + k*d := by
  induction k generalizing acc held h with
  | zero => simp [sweepFrom]
  | succ k ih =>
    obtain ⟨_,_,inv,space⟩ := draw_spec d h
    rw [sweepFrom]
    obtain ⟨same,bound⟩ := ih (fun i => a i.succ)
      (switch (a 0 && !held) (offer (p.parse (draw d h).1)) acc).value
      (held || a 0) (draw d h).2
    refine ⟨same.trans inv,?_⟩
    rw [Nat.succ_mul]
    omega

/-- The previous counters for any source, even a short one. -/
theorem sweep_cost (p : Layout α d) (offer : α → Cell n m)
    (k : ℕ) (a : Bus k) (acc : Cell n m) (s : List Bool) :
    let x := sweep p offer acc k a s
    x.reads = k*d ∧ x.out.gates = k*muxPrice n m := by
  have size (w : ℕ) (xs : List Bool) : (pull w xs).reads = w := by
    induction w generalizing xs with
    | zero => rfl
    | succ w ih => simp only [pull,ih]
  induction k generalizing s with
  | zero => simp [sweep]
  | succ k ih =>
    obtain ⟨r,g⟩ := ih (fun i => a i.succ) (fetch p s).rest
    have read : (fetch p s).reads = d := size d s
    simp [sweep,r,g,read,blend_gates,Nat.succ_mul,add_comm]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.first_set
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.sweep_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.sweep_cost
