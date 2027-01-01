import URMStorageTerminal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

def back (h : Cursor) := Spindle.ForkStep.Turn.transfer ⟨h.saved,[]⟩ ⟨h.src,[]⟩

theorem back_spec (n m r : ℕ) (t b : List Bool) :
    let s := HeadTape.execute n m r t b
    let z := back (endPos n m r s)
    z.src.live = [] ∧ z.dst.live = t ∧ z.work ≤ 5*readCost n m r+1 := by
  let s := HeadTape.execute n m r t b
  let h := endPos n m r s
  obtain ⟨done,out,price,_⟩ := Spindle.turn_eq ⟨h.saved,[]⟩ ⟨h.src,[]⟩
  have orig : HeadTape.contents h = t := by
    rw [← home_eq]
    exact rewind_eq n m r t b
  have len : h.saved.length ≤ s.saved.length+pinBits n m r :=
    (HeadTape.draw_spec (pinBits n m r) ⟨s.saved,s.pass.rest⟩).2.2.2
  have cap : s.saved.length ≤ codeBits n m r := (HeadTape.execute_space n m r t b).2
  simp only [back,Spindle.ForkStep.Turn.transfer_eq]
  refine ⟨done,out.trans orig,price.le.trans ?_⟩
  change 5*h.saved.length+1 ≤ _
  unfold readCost tapeBits
  omega

/-- Observe the unread suffix before rewinding. This is a proof
observation only. The named program has empty suffix. -/
def report (z : Exit) : PlayedBits × ℕ :=
  let p := back z.tailPos
  let v := z.result.files
  (⟨z.result.out.live,z.tailPos.src,p.dst.live,v.bank.field.source.live,
    v.regs.field.source.live,z.next,z.reads,z.result.writes,z.next.steps.length⟩,
    z.work+p.work)

theorem report_eq {n m r : ℕ} {t b : List Bool} {z : Exit}
    (ok : Finished z n m r (HeadTape.execute n m r t b)) :
    (report z).1 = playBits (kit n m r) t b := by
  let s := HeadTape.execute n m r t b
  have tail : (endPos n m r s).src = (fetch (pinLayout n m r) s.pass.rest).rest :=
    port_rest (pinLayout n m r) ⟨s.saved,s.pass.rest⟩
  unfold s at tail
  obtain ⟨pass,bank,_⟩ := HeadTape.execute_spec n m r t b
  obtain ⟨reads,writes⟩ := traffic n m r t b
  have length := (HeadTape.stack_extent n m r t b).1
  have backHome := (back_spec n m r t b).2.1
  simp only [report,ok.pos,ok.next,ok.out,ok.reads,ok.writes,file_src ok.files.1,
    file_src ok.files.2,tail,backHome,playBits_eq,reads,writes,output_eq]
  simp only [endWord,kit,Extent.marks_length,pass,bank,length,writeCost,Nat.succ_mul,evaluate]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.back_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.report_eq
