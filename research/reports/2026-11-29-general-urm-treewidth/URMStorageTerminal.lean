import URMStorageClose

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

structure Exit where
  result : Closed
  tailPos : Cursor
  next : Kit
  reads : ℕ
  spent : ℕ
  ports : ℕ

def Exit.work (z : Exit) := z.spent+z.result.files.work

/-- Read the terminal pin after the failed step test. The new
step word comes from the returned past timer. -/
def terminal (u : Deck) : Exit :=
  let p := pin u.clocks u.program
  let a := portCopy u.socket
  let x := readPin a.made u.files p.1.value
  let r := closeFiles x.files x.bits
  let c := p.1.clocks
  let h := c.edges.length*a.kept.length+c.past.length*c.cell.length
  ⟨r,p.1.head,⟨c.cell,c.edges,a.kept,c.past⟩,u.reads+p.1.reads+h,u.spent+p.2+1,
    u.ports+(a.extra+x.ports)⟩

def endPos (n m j : ℕ) (s : HeadTape.Stage) :=
  (draw (pinBits n m j) ⟨s.saved,s.pass.rest⟩).2

def endWord (n m j : ℕ) (s : HeadTape.Stage) :=
  record (cellLayout n m)
    (plug s.bank s.pass.stack (fetch (pinLayout n m j) s.pass.rest).value).out.value

structure Finished (z : Exit) (n m j : ℕ) (s : HeadTape.Stage) : Prop where
  pos : z.tailPos = endPos n m j s
  next : z.next = kit n m j
  files : readyFiles z.result.files n m s.bank []
  out : z.result.out.live = endWord n m j s
  reads : z.reads = readCost n m j
  writes : z.result.writes = s.pass.stack.length+cellBits n m

def lastPrice (n m j a : ℕ) :=
  32*(pinBits n m j+(bankSize n m+j*cellBits n m))+9*(m+j)+12+
    (10*cellBits n m+2)+(3*a+1)+1

theorem terminal_spec {u : Deck} {n m j : ℕ} {s : HeadTape.Stage} (ok : Fits u n m j s) :
    let z := terminal u
    Finished z n m j s ∧ z.work ≤ u.work+lastPrice n m j s.pass.stack.length ∧
      z.result.files.space+cells z.result.out ≤
        u.files.space+7*(bankSize n m+j*cellBits n m)+2*cellBits n m := by
  obtain ⟨p,price⟩ := pin_spec n m j ⟨s.saved,s.pass.rest⟩
  obtain ⟨data,valid,f,g⟩ := readPin_spec ok.files (fetch (pinLayout n m j) s.pass.rest).value
  obtain ⟨files,out,writes,fee,space⟩ := closeFiles_spec valid (endWord n m j s)
  have len : (endWord n m j s).length = cellBits n m := record_length _ _
  rw [len] at writes fee space
  change _ = endWord n m j s at data
  simp only [terminal,ok.time,ok.code,ok.socket,p,portCopy_eq,duplicate_eq,data]
  refine ⟨⟨rfl,rfl,files,out,?_,writes⟩,?_,?_⟩
  · simp only [timers,Extent.marks_length,ok.traffic]
    exact reads_eq n m j
  · simp only [Exit.work,Deck.work,fee,lastPrice]
    omega
  · omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.terminal_spec
