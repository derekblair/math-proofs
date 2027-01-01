import URMExtentDrive

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
open Routing
open Memory.Frame (marks)

structure Played (n m : ℕ) where
  out : HeadTape.Replay n m
  clock : List Bool
  cost : ℕ

/-- Release registers and return the program as before. Expose
the rebuilt counter beside the program for the next solve. -/
def play (n m : ℕ) (clock t b : List Bool) : Played n m :=
  let c := startBlocks n m clock t b
  let r := c.clock.length
  let u := c.stage
  let w := HeadTape.port (pinLayout n m r) u.saved u.pass.rest
  let z := HeadTape.readPin u.bank u.pass.stack w.1.value
  let a := emit [] (record (cellLayout n m) z.scan.out.value)
  let h := HeadTape.rewind (tapeBits n m r) ⟨w.2,w.1.rest⟩
  let free := HeadTape.release (r*cellBits n m) z.stack 0
  ⟨⟨⟨⟨z.scan.out.value,u.pass.gates+z.scan.out.gates⟩,a.1,w.1.rest,
    u.pass.reads+w.1.reads+z.scan.reads,u.pass.writes+a.2⟩,
    h.src,z.bank,free.1,u.extra+7*w.1.reads+z.extra+a.2+free.2⟩,c.clock,c.cost⟩

theorem play_eq (n m r : ℕ) (t b : List Bool) :
    play n m (marks r) t b = ⟨Serial.replay n m r t b,marks r,5*r+1⟩ := by
  simp only [play,startBlocks_eq,marks_length,Serial.replay]

variable {n m : ℕ}

/-- Carry the same clock through the conditioned bank and the
packed-field comparison. -/
def probe (clock t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1)) (q d : Bus m) :
    HeadTape.Trial m × List Bool × ℕ :=
  let x := HeadTape.port (bankLayout n m) [] b
  let a := streamBank x.1.value q d
  let home := HeadTape.rewind (spanBits (2+(n+1)) m) ⟨x.2,x.1.rest⟩
  let p := play n m clock t a.bits
  let y := p.out
  let c := countProbe w k y.result.out.value
  let free := HeadTape.release (bankSize n m) y.bank 0
  (⟨⟨⟨c.1.value,a.gates+y.result.out.gates+c.1.gates⟩,x.1.reads+y.result.reads,
    bankSize n m+y.result.writes⟩,y.code,home.src,free.1,
    7*x.1.reads+y.extra+(a.work-bankSize n m)+free.2+c.2⟩,p.clock,p.cost)

theorem probe_eq (r : ℕ) (t b : List Bool) (w : Bus (n+1)) (k : Bus (m+1)) (q d : Bus m) :
    probe (marks r) t b w k q d = (Serial.trial n m r t b w k q d,marks r,5*r+1) := by
  simp only [probe,play_eq,Serial.trial]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.play_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Extent.probe_eq
