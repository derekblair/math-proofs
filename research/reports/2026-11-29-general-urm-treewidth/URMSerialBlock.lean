import URMSerialPorts
import URMHeadEval

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open Routing
variable {n m j : ℕ}

def issue (b s : List Bool) (w : Block n m j) : HeadTape.Access n m :=
  let x := HeadTape.readPin b s w.left
  let y := HeadTape.readPin x.bank x.stack w.right
  let a := arithmetic x.scan.out.value y.scan.out.value
  let u := HeadTape.run w.alt a.best a.prod
  let v := HeadTape.readSkip y.bank w.left
  let z := HeadTape.run w.skip v.scan.out.value u.1.value
  ⟨⟨⟨z.1.value,x.scan.out.gates+y.scan.out.gates+a.gates+u.1.gates+
      v.scan.out.gates+z.1.gates⟩,x.scan.reads+y.scan.reads+v.scan.reads⟩,
    v.home,y.stack,x.extra+y.extra+v.extra+u.2+z.2+a.extra⟩

theorem issue_eq (b s : List Bool) (w : Block n m j) :
    issue b s w = ⟨issueBlock b s w,b,s,HeadTape.blockFee n m j+fee n m⟩ := by
  simp only [issue,HeadTape.readPin_eq,HeadTape.readSkip_eq,arithmetic_eq,
    HeadTape.run_eq,issueBlock,HeadTape.blockFee,add_assoc]

def cycle (n m j : ℕ) (u : HeadTape.Stage) : HeadTape.Stage :=
  let w := HeadTape.port (blockLayout n m j) u.saved u.pass.rest
  let y := issue u.bank u.pass.stack w.1.value
  let t := emit y.stack (record (cellLayout n m) y.scan.out.value)
  ⟨⟨t.1,w.1.rest,u.pass.gates+y.scan.out.gates,
    u.pass.reads+w.1.reads+y.scan.reads,u.pass.writes+t.2⟩,y.bank,w.2,
    u.extra+7*w.1.reads+y.extra+t.2⟩

def addFee (u : HeadTape.Stage) (k : ℕ) : HeadTape.Stage :=
  { u with extra := u.extra+k }

theorem cycle_eq (n m j : ℕ) (u : HeadTape.Stage) (k : ℕ) :
    cycle n m j (addFee u k) = addFee (HeadTape.cycle n m j u) (k+fee n m) := by
  simp only [cycle,addFee,HeadTape.cycle,issue_eq,HeadTape.issue_eq]
  congr 1 <;> omega

theorem block_lower (b s : List Bool) (w : Block n m j) :
    fee n m ≤ 13*(issueBlock b s w).out.gates := by
  have h := fee_le n m
  simp only [issueBlock,product_gates,compete_gates]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.issue_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.cycle_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.block_lower
