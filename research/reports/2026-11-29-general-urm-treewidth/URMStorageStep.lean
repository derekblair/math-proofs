import URMStorageDeck

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

def stepDeck (u : Deck) : Deck :=
  let x := instruction u.clocks u.program
  let y := issue u.socket u.files x.1.value
  let t := x.1.clocks
  let h := 3*(t.edges.length*u.socket.length)+2*t.past.length*t.cell.length
  let c := {t with past := (putBit true ⟨t.past,[]⟩).live}
  ⟨x.1.head,c,y.2,commit y.1.files y.1.bits,u.reads+x.1.reads+h,u.spent+x.2+5,u.ports+y.1.ports⟩

def scans (n m j : ℕ) := 3*bankSize n m+2*j*cellBits n m

def stepPrice (n m j : ℕ) :=
  32*(blockBits n m j+scans n m j)+9*(3*m+2*j)+36+10*cellBits n m

/-- Charge five operations to pop the current mark and push one
on the returned past clock. Neither ledger drives a transition. -/
theorem stepDeck_spec {u : Deck} {n m j : ℕ} {s : HeadTape.Stage}
    (ok : Fits u n m j s) :
    Fits (stepDeck u) n m (j+1) (HeadTape.cycle n m j s) ∧
      (stepDeck u).work ≤ u.work+stepPrice n m j ∧
      (stepDeck u).files.space ≤ u.files.space+7*scans n m j+2*cellBits n m := by
  obtain ⟨p,price⟩ := instruction_spec n m j ⟨s.saved,s.pass.rest⟩
  let w := (fetch (blockLayout n m j) s.pass.rest).value
  obtain ⟨bits,clock,ready,fee,cap⟩ := issue_spec ok.files w
  obtain ⟨stored,paid,room⟩ := commit_spec ready (issueBlock s.bank s.pass.stack w).out.value
  unfold w at bits clock stored paid room fee cap
  simp only [stepDeck,ok.time,ok.code,ok.socket,p,bits,clock]
  refine ⟨?_,?_,?_⟩
  · rw [HeadTape.cycle_eq]
    refine ⟨rfl,?_,rfl,?_,?_⟩
    · simp only [timers,putBit,marks_succ j]
    · simp only [advance,emit_spec]
      exact stored
    · simp only [timers,Extent.marks_length,ok.traffic,prefixReads,bankSize]
  · simp only [Deck.work,paid,stepPrice,scans]
    omega
  · unfold scans
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.stepDeck_spec
