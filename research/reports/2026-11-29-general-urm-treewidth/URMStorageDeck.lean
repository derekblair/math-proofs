import URMStorageParser

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

structure Deck where
  program : Cursor
  clocks : Timers
  socket : List Bool
  files : Files
  reads : ℕ
  spent : ℕ
  ports : ℕ

def Deck.work (u : Deck) := u.spent+u.files.work

/-- Only the two file packs persist with all their free cells.
Start their two timers from physical copies on fresh destinations.
The kept words remain available to the parser and arithmetic. -/
def startDeck (u : Kit) (t b : List Bool) : Deck :=
  let x := Spindle.ForkStep.execute .copy ⟨u.socket,[]⟩ [] [] []
  let y := Spindle.ForkStep.execute .copy ⟨u.cell,[]⟩ [] [] []
  let bank := Spindle.load ⟨x.made.live,[]⟩ ⟨b,[]⟩ [] [] [] [] []
  let regs := Spindle.load ⟨y.made.live,[]⟩ ⟨[],[]⟩ [] [] [] [] []
  ⟨⟨[],t⟩,⟨y.kept.live,u.edges,[]⟩,x.kept.live,⟨bank,regs⟩,0,x.work+y.work,0⟩

structure Fits (u : Deck) (n m j : ℕ) (s : HeadTape.Stage) : Prop where
  code : u.program = ⟨s.saved,s.pass.rest⟩
  time : u.clocks = timers n m j
  socket : u.socket = marks (2+(n+1))
  files : readyFiles u.files n m s.bank s.pass.stack
  traffic : u.reads = prefixReads n m j

def opening (n m : ℕ) := forkFee (2+(n+1))+forkFee (cellBits n m)

theorem startDeck_spec (n m : ℕ) (t b : List Bool) :
    let u := startDeck (kit n m 0) t b
    Fits u n m 0 (HeadTape.execute n m 0 t b) ∧ u.work = opening n m ∧
      u.files.space = b.length+(2+(n+1))+cellBits n m := by
  obtain ⟨a,x,c⟩ := Spindle.copyHead_eq ⟨marks (2+(n+1)),[]⟩ [] [] []
  obtain ⟨d,y,f⟩ := Spindle.copyHead_eq ⟨marks (cellBits n m),[]⟩ [] [] []
  refine ⟨⟨rfl,?_,?_,?_,rfl⟩,?_,?_⟩
  · simp only [startDeck,Spindle.ForkStep.execute_copy,kit,d,timers] <;> rfl
  · simp only [startDeck,Spindle.ForkStep.execute_copy,kit,a]
  · simp only [startDeck,Spindle.ForkStep.execute_copy,kit,x,y]
    exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩⟩
  · simp only [Deck.work,Files.work,startDeck,Spindle.ForkStep.execute_copy,kit,Spindle.load,c,f,Extent.marks_length,
      opening,add_zero]
  · simp only [Files.space,startDeck,Spindle.ForkStep.execute_copy,kit,x,y,Spindle.load,size,Spindle.footprint,cells,
      List.length_nil,Extent.marks_length]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.startDeck_spec
