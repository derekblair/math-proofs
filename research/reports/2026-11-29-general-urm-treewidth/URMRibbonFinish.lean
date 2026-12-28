import URMRibbonBlocks

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks)

structure Played (n m : ℕ) where
  out : HeadTape.Replay n m
  next : Kit
  count : ℕ

/-- Use the returned past timer for the final register selectors
and keep it for the next solve. The old release fee is expressed
in terms of the writes already counted. Clearing uses no size. -/
def finish (n m : ℕ) (a : Machine) : Played n m :=
  let u := a.stage
  let w := readLead n m a.ctrl.row ⟨u.saved,u.pass.rest⟩
  let v := lookupLead ⟨a.ctrl.socket,w.clocks.cell⟩ u.bank u.pass.stack w.value
  let z := v.1
  let t := pushBits [] (record (cellLayout n m) z.scan.out.value)
  let k : Kit := ⟨v.2.cell,w.clocks.edges,v.2.socket,w.clocks.past⟩
  ⟨⟨⟨⟨z.scan.out.value,u.pass.gates+z.scan.out.gates⟩,t.1,w.head.src,
    u.pass.reads+w.reads+z.scan.reads,u.pass.writes+t.2⟩,
    home w.head,z.bank,clearTape z.stack,
    u.extra+7*w.reads+z.extra+t.2+2*u.pass.writes⟩,k,a.count⟩

theorem final_home (n m r : ℕ) (t b : List Bool) :
    let u := Serial.execute n m r t b
    home (draw (pinBits n m r) ⟨u.saved,u.pass.rest⟩).2 = t := by
  intro u
  rw [home_eq,(HeadTape.draw_spec (pinBits n m r) ⟨u.saved,u.pass.rest⟩).2.2.1]
  unfold u
  rw [Serial.execute_eq]
  exact (HeadTape.execute_space n m r t b).1

theorem final_port (n m r : ℕ) (h : Cursor) :
    readLead n m (timers n m r) h =
      ⟨flatten (fetch (pinLayout n m r) h.src).value,
        (draw (pinBits n m r) h).2,timers n m r,pinBits n m r⟩ := by
  rw [lead_eq,port_value]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.final_home
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.final_port
