import URMSerialProgram
import URMHeadQuery

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing

/-- Return the program and bank and discard the registers after
the last pin. The final pin runs no arithmetic block. -/
def replay (n m r : ℕ) (t b : List Bool) : HeadTape.Replay n m :=
  let u := execute n m r t b
  let w := HeadTape.port (pinLayout n m r) u.saved u.pass.rest
  let z := HeadTape.readPin u.bank u.pass.stack w.1.value
  let a := emit [] (record (cellLayout n m) z.scan.out.value)
  let h := HeadTape.rewind (tapeBits n m r) ⟨w.2,w.1.rest⟩
  let free := HeadTape.release (r*cellBits n m) z.stack 0
  ⟨⟨⟨z.scan.out.value,u.pass.gates+z.scan.out.gates⟩,a.1,w.1.rest,
    u.pass.reads+w.1.reads+z.scan.reads,u.pass.writes+a.2⟩,
    h.src,z.bank,free.1,u.extra+7*w.1.reads+z.extra+a.2+free.2⟩

theorem replay_eq (n m r : ℕ) (t b : List Bool) :
    replay n m r t b =
      ⟨evaluate n m r t b,t,b,[],HeadTape.evalFee n m r+r*fee n m⟩ := by
  let y := HeadTape.replay n m r t b
  have h : replay n m r t b = { y with extra := y.extra+r*fee n m } := by
    simp only [replay,execute_eq,addFee,y,HeadTape.replay]
    congr 1 <;> omega
  rw [h]
  simp only [y,HeadTape.replay_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.replay_eq
