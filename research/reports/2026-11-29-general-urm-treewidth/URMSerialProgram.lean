import URMSerialBlock

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing

def drive (n m : ℕ) : ℕ → ℕ → HeadTape.Stage → HeadTape.Stage
  | 0, _, u => u
  | r+1, j, u => drive n m r (j+1) (cycle n m j u)

theorem drive_eq (n m r j : ℕ) (u : HeadTape.Stage) (k : ℕ) :
    drive n m r j (addFee u k) =
      addFee (HeadTape.process n m r j u) (k+r*fee n m) := by
  induction r generalizing j u k with
  | zero => simp only [drive,HeadTape.process,zero_mul,add_zero]
  | succ r ih =>
    rw [drive,cycle_eq,ih,HeadTape.process,Nat.succ_mul]
    have h : k+fee n m+r*fee n m = k+(r*fee n m+fee n m) := by omega
    rw [h]

def execute (n m r : ℕ) (t b : List Bool) :=
  drive n m r 0 ⟨⟨[],t,0,0,0⟩,b,[],0⟩

theorem execute_eq (n m r : ℕ) (t b : List Bool) :
    execute n m r t b = addFee (HeadTape.execute n m r t b) (r*fee n m) := by
  simpa only [zero_add] using
    drive_eq n m r 0 ⟨⟨[],t,0,0,0⟩,b,[],0⟩ 0

theorem prefix_lower (n m r : ℕ) (t b : List Bool) :
    r*fee n m ≤ 13*(executeList n m b t r).gates := by
  induction r with
  | zero => simp
  | succ j ih =>
    let u := executeList n m b t j
    have a := block_lower b u.stack (fetch (blockLayout n m j) u.rest).value
    rw [Nat.succ_mul,executeList,advance]
    dsimp only [u] at a
    omega

theorem eval_lower (n m r : ℕ) (t b : List Bool) :
    r*fee n m ≤ 13*(evaluate n m r t b).out.gates := by
  have h := prefix_lower n m r t b
  simp only [evaluate]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.drive_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.execute_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.prefix_lower
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.eval_lower
