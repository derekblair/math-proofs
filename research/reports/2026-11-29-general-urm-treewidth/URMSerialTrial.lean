import URMSerialScalar
import URMSerialChange

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {n m : ℕ}

def trial (n m r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (q d : Bus m) : HeadTape.Trial m :=
  let x := HeadTape.port (bankLayout n m) [] b
  let a := streamBank x.1.value q d
  let home := HeadTape.rewind (spanBits (2+(n+1)) m) ⟨x.2,x.1.rest⟩
  let y := replay n m r t a.bits
  let c := countProbe w k y.result.out.value
  let free := HeadTape.release (bankSize n m) y.bank 0
  ⟨⟨⟨c.1.value,a.gates+y.result.out.gates+c.1.gates⟩,x.1.reads+y.result.reads,
    bankSize n m+y.result.writes⟩,y.code,home.src,free.1,
    7*x.1.reads+y.extra+(a.work-bankSize n m)+free.2+c.2⟩

def probeFee (n m r : ℕ) := r*fee n m+scalarFee n m

theorem trial_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1)) (q d : Bus m) :
    trial n m r t b w k q d =
      ⟨query n m r t b w k q d,t,b,[],HeadTape.probeFee n m r+probeFee n m r+bankExtra n m⟩ := by
  let y := HeadTape.trial n m r t b w k q d
  have h : trial n m r t b w k q d = { y with extra := y.extra+probeFee n m r+bankExtra n m } := by
    simp only [trial,streamBank_eq,replay_eq,countProbe_eq,y,HeadTape.trial,
      HeadTape.replay_eq,probeFee,emit_spec,List.append_nil,frames_length,bankSize]
    congr 1 <;> omega
  rw [h]
  simp only [y,HeadTape.trial_eq]

theorem query_lower (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (q d : Bus m) :
    probeFee n m r ≤ 13*(query n m r t b w k q d).out.gates := by
  let a := condition (fetch (bankLayout n m) b).value q d
  have h := eval_lower n m r t (emit [] (frames (socketLayout n) a.value)).1
  have l := scalar_le n m
  dsimp only [a] at h
  simp only [query,scalar_gates,probeFee]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.trial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.query_lower
