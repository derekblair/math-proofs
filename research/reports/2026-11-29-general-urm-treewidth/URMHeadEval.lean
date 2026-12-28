import URMHeadRelease
import URMSequentialEval

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
open Routing

structure Replay (n m : ℕ) where
  result : Result n m
  code : List Bool
  bank : List Bool
  released : List Bool
  extra : ℕ

def evalFee (n m r : ℕ) :=
  prefixFee n m r + 7*pinBits n m r + pinFee n m r + cellBits n m + 2*(r*cellBits n m)

/-- Record the unread suffix at the last pin, then return all
consumed program bits. The next query can use the very same tape. -/
def replay (n m r : ℕ) (t b : List Bool) : Replay n m :=
  let u := execute n m r t b
  let w := port (pinLayout n m r) u.saved u.pass.rest
  let z := readPin u.bank u.pass.stack w.1.value
  let a := emit [] (record (cellLayout n m) z.scan.out.value)
  let h := rewind (tapeBits n m r) ⟨w.2,w.1.rest⟩
  let free := release (r*cellBits n m) z.stack 0
  ⟨⟨⟨z.scan.out.value,u.pass.gates+z.scan.out.gates⟩,a.1,w.1.rest,
    u.pass.reads+w.1.reads+z.scan.reads,u.pass.writes+a.2⟩,
    h.src,z.bank,free.1,u.extra+7*w.1.reads+z.extra+a.2+free.2⟩

theorem code_home (n m r : ℕ) (t b : List Bool) :
    let u := execute n m r t b
    let w := port (pinLayout n m r) u.saved u.pass.rest
    rewind (tapeBits n m r) ⟨w.2,w.1.rest⟩ = ⟨[],t⟩ := by
  intro u w
  obtain ⟨inv,space⟩ := execute_space n m r t b
  obtain ⟨same,bound⟩ := port_space (pinLayout n m r) u.saved u.pass.rest
  have fit : w.2.length ≤ tapeBits n m r :=
    bound.trans (Nat.add_le_add_right space _)
  rw [rewind_spec (tapeBits n m r) ⟨w.2,w.1.rest⟩ fit]
  unfold w
  rw [port_eq,same]
  exact congrArg (fun xs => Cursor.mk [] xs) inv

theorem replay_eq (n m r : ℕ) (t b : List Bool) :
    replay n m r t b = ⟨evaluate n m r t b,t,b,[],evalFee n m r⟩ := by
  obtain ⟨pass,bank,fee⟩ := execute_spec n m r t b
  have home := code_home n m r t b
  dsimp only at home
  simp only [replay,home]
  simp only [pass,bank,fee,port_eq,readPin_eq,evaluate,emit_spec,record_length,read_size,
    release_all (stack_extent n m r t b).1,evalFee]

theorem eval_paid (n m r : ℕ) (t b : List Bool) :
    let y := evaluate n m r t b
    evalFee n m r ≤ 12*y.reads+8*y.out.gates+3*y.writes := by
  let u := executeList n m b t r
  have size := (stack_extent n m r t b).2
  have a := prefix_paid n m r t b
  have c := pin_paid b u.stack (fetch (pinLayout n m r) u.rest).value
  dsimp only [u] at c
  simp only [evalFee,evaluate,read_size,emit_spec,record_length]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.code_home
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.replay_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.HeadTape.eval_paid
