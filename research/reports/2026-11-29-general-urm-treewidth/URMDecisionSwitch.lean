import URMMillCore
import URMStorageArithmetic

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {n m : ℕ}

def switchCell (a : Bool) (x y : List Bool) : List Bool × ℕ :=
  let u := Shuttle.word (.switch a) x y false
  (u.bits,u.work)

theorem switchCell_eq (a : Bool) (x y : Cell n m) :
    switchCell a (record (cellLayout n m) x) (record (cellLayout n m) y) =
      (mixWords a (record (cellLayout n m) x) (record (cellLayout n m) y),
        17*cellBits n m+2) := by
  have same (u v : List Bool) : mixWords a u v = (Serial.choose a u v).bits := rfl
  simp only [switchCell,record,Shuttle.word_eq,pair_eq,expected,same,Serial.choose_eq,pairFee,gates] <;> rfl

/-- Both assembled cells are consumed by a serial switch. The
port counter excludes the core, charged separately per block. -/
def selectArithmetic (u : List Bool) (a : Bool) (xs ys : List Bool) :
    (List Bool × List Bool) × ℕ :=
  let x := Spindle.scoreHeads ⟨u,[]⟩ ⟨xs,[]⟩
  let y := Spindle.scoreHeads x.socket ⟨ys,[]⟩
  let z := Mill.compute (Spindle.strips x.output) (Spindle.strips y.output)
  let b := assemble z.best
  let p := assemble z.prod
  let v := switchCell a b.1.live p.1.live
  ((v.1,y.socket.live),x.work+y.work+b.2+p.2+v.2)

theorem selectArithmetic_eq (a : Bool) (x y : Cell n m) :
    let u := marks (2+(n+1))
    let l := record (cellLayout n m) x
    let r := record (cellLayout n m) y
    let prev := arithmetic u a l r
    selectArithmetic u a l r = (prev.1,prev.2+(17*cellBits n m+2)) := by
  let h : Head := ⟨marks (2+(n+1)),[]⟩
  obtain ⟨tx,l,_⟩ := Spindle.scoreHeads_spec h ⟨record (cellLayout n m) x,[]⟩
  obtain ⟨_,r,_⟩ := Spindle.scoreHeads_spec h ⟨record (cellLayout n m) y,[]⟩
  have built (s : Strips) := (assemble_spec s).1
  unfold h at tx l r
  simp only [selectArithmetic,arithmetic,tx,l,r,parts_eq,Mill.compute_eq,operate_eq,built,pack_eq,switchCell_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.switchCell_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.selectArithmetic_eq
