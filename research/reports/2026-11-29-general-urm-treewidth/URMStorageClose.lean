import URMStoragePrefix
import URMDrainStepClose

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

structure Closed where
  files : Files
  out : Head
  writes : ℕ

/-- Write the answer above a fresh stop. Reuse the register
hit stack for this last turn, then pop the old file to its stop. -/
def closeFiles (v : Files) (xs : List Bool) : Closed :=
  let u := v.regs
  let x := Spindle.ForkStep.Turn.prepend ⟨xs,[]⟩ u.stack ⟨[],[]⟩
  let z := Decision.DrainStep.emptyHead u.field.source
  let file : Pack := ⟨{u.field with source := z.1},x.1,u.work+x.2.2+z.2⟩
  ⟨⟨v.bank,file⟩,x.2.1,u.field.source.live.length+xs.length⟩

theorem closeFiles_spec {v : Files} {n m : ℕ} {b s : List Bool}
    (ok : readyFiles v n m b s) (xs : List Bool) :
    let z := closeFiles v xs
    readyFiles z.files n m b [] ∧ z.out.live = xs ∧
      z.writes = s.length+xs.length ∧
      z.files.work = v.work+(10*xs.length+2)+(3*s.length+1) ∧
      z.files.space+cells z.out ≤ v.space+2*xs.length := by
  obtain ⟨bank,armed,clock,pos,empty⟩ := ok
  have src := congrArg Cursor.src pos
  have saved := congrArg Cursor.saved pos
  dsimp only [Spindle.cursor] at src saved
  obtain ⟨a,out,fee,tmp,dst⟩ := prepend_spec ⟨xs,[]⟩ v.regs.stack ⟨[],[]⟩ empty
  obtain ⟨done,price,space⟩ := Spindle.drain_eq v.regs.field.source
  rw [src] at price
  rw [List.append_nil] at out
  refine ⟨⟨bank,armed,clock,?_,a⟩,out,?_,?_,?_⟩
  · simp only [closeFiles,Spindle.ForkStep.Turn.prepend_eq,Decision.DrainStep.emptyHead_eq,Spindle.cursor,saved,done]
  · simp only [closeFiles,src]
  · simp only [closeFiles,Spindle.ForkStep.Turn.prepend_eq,Decision.DrainStep.emptyHead_eq,Files.work,fee,price,add_assoc]
  · have zero : cells ⟨[],[]⟩ = 0 := rfl
    simp only [closeFiles,Spindle.ForkStep.Turn.prepend_eq,Decision.DrainStep.emptyHead_eq,Files.space,size,Spindle.footprint,space]
    rw [zero] at dst
    omega

theorem file_src {v : Pack} {d : ℕ} {s : List Bool}
    (ok : linked v d ⟨[],s⟩ []) : v.field.source.live = s :=
  congrArg Cursor.src ok.2.2.1

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.closeFiles_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.file_src
