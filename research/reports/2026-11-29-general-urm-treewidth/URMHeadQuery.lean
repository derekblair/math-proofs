import URMHeadEval
import URMSequentialProbe

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing
variable {n m : ℕ}

structure Trial (m : ℕ) where
  test : Measured (Bus (m+1))
  code : List Bool
  bank : List Bool
  released : List Bool
  extra : ℕ

def probeFee (n m r : ℕ) := 7*bankSize n m + evalFee n m r + 3*bankSize n m

/-- Read and return the original inputs, write a fresh conditioned
bank, use it on all passes, then release its entire extent. -/
def trial (n m r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1))
    (q d : Bus m) : Trial m :=
  let x := port (bankLayout n m) [] b
  let a := condition x.1.value q d
  let h := emit [] (frames (socketLayout n) a.value)
  let home := rewind (spanBits (2+(n+1)) m) ⟨x.2,x.1.rest⟩
  let y := replay n m r t h.1
  let c := scalar w k y.result.out.value
  let free := release (bankSize n m) y.bank 0
  ⟨⟨⟨c.value,a.gates+y.result.out.gates+c.gates⟩,x.1.reads+y.result.reads,
    h.2+y.result.writes⟩,y.code,home.src,free.1,7*x.1.reads+y.extra+h.2+free.2⟩

theorem free_bank (a : Bank n m) :
    release (bankSize n m) (frames (socketLayout n) a) 0 = ([],2*bankSize n m) :=
  release_all (frames_length (socketLayout n) a)

theorem trial_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1)) (q d : Bus m) :
    trial n m r t b w k q d =
      ⟨query n m r t b w k q d,t,b,[],probeFee n m r⟩ := by
  have home := port_home (bankLayout n m) b
  simp only [trial,home]
  simp only [port_eq,replay_eq,query,read_size,emit_spec,List.append_nil,frames_length,
    free_bank,spanBits_eq,probeFee]
  simp only [bankSize]
  <;> congr 1 <;> omega

def credit {α : Type} (v : Measured α) := 12*v.reads + 8*v.out.gates + 3*v.writes

theorem query_paid (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1)) (q d : Bus m) :
    probeFee n m r ≤ credit (query n m r t b w k q d) := by
  let a := condition (fetch (bankLayout n m) b).value q d
  have y := eval_paid n m r t (frames (socketLayout n) a.value)
  dsimp only [a] at y
  simp only [probeFee,credit,query,read_size,spanBits_eq,emit_spec,List.append_nil,frames_length,
    bankSize]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.free_bank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.trial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.query_paid
