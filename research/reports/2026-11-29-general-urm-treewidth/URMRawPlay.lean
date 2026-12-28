import URMRawStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

structure PlayedBits where
  bits : List Bool
  rest : List Bool
  code : List Bool
  bank : List Bool
  released : List Bool
  next : Kit
  reads : ℕ
  writes : ℕ
  count : ℕ

/-- The last pin returns the spent instruction marks as the
next block clock. Preserve the unread suffix before rewinding. -/
def playBits (u : Kit) (t b : List Bool) : PlayedBits :=
  let s := executeBits u t b
  let x := readWire s.clocks.row s.program
  let z := lookupWire ⟨s.clocks.socket,x.clocks.cell⟩ s.bank s.file x.value
  let v := pushBits [] z.bits
  let tail := duplicate x.head.src
  let k : Kit := ⟨z.clocks.cell,x.clocks.edges,z.clocks.socket,x.clocks.past⟩
  ⟨v.1,tail.made,home ⟨x.head.saved,tail.kept⟩,z.bank,clearTape z.stack,k,
    s.reads+x.reads+z.reads,s.writes+v.2,s.count⟩

theorem rewind_eq (n m r : ℕ) (t b : List Bool) :
    let s := HeadTape.execute n m r t b
    home (draw (pinBits n m r) ⟨s.saved,s.pass.rest⟩).2 = t := by
  intro s
  rw [home_eq,(HeadTape.draw_spec (pinBits n m r) ⟨s.saved,s.pass.rest⟩).2.2.1]
  exact (HeadTape.execute_space n m r t b).1

theorem playBits_eq (n m r : ℕ) (t b : List Bool) :
    playBits (kit n m r) t b =
      let z := evaluate n m r t b
      PlayedBits.mk z.bits z.rest t b [] (kit n m r) z.reads z.writes r := by
  have w : Widths.mk (marks (2+(n+1))) (timers n m r).cell = widths n m := rfl
  obtain ⟨pass,bank,_⟩ := HeadTape.execute_spec n m r t b
  have back := rewind_eq n m r t b
  dsimp only at back
  have rest := port_rest (pinLayout n m r)
    ⟨(HeadTape.execute n m r t b).saved,(HeadTape.execute n m r t b).pass.rest⟩
  have eta (h : Cursor) : Cursor.mk h.saved h.src = h := by rfl
  simp only [playBits,executeBits_eq,snapshot,control,readWire_port,w,lookupWire_eq,
    duplicate_eq,eta,push_eq,clear_eq,back]
  simp only [rest]
  simp only [pass,bank,evaluate,HeadTape.read_size,widths,timers,kit]

theorem output_eq (n m r : ℕ) (t b : List Bool) :
    (evaluate n m r t b).bits =
      record (cellLayout n m) (evaluate n m r t b).out.value := by
  simp only [evaluate,emit_spec,List.append_nil]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.rewind_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.playBits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.output_eq
