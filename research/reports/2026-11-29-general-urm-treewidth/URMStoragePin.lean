import URMStorageRetire

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

variable {n m j : ℕ} {b s : List Bool} {v : Files}

/-- Each hit has its own output head. The empty stack left by
settling the hit stays with its pack for the next pass. -/
def readPin (u : List Bool) (v : Files) (x : Wire) : Value :=
  let a := stepped x.edges [] v.bank
  let y := chooseEdge u x.base a.hit
  let c := stepped x.regs [] v.regs
  let z := retireRegister ⟨y.1,[]⟩ c.hit
  ⟨z.out.live,⟨a.data,c.data⟩,y.2+z.work⟩

theorem readPin_spec (ok : readyFiles v n m b s) (x : PinWord n m j) :
    let z := readPin (marks (2+(n+1))) v (wire x)
    let k := bankSize n m+j*cellBits n m
    z.bits = record (cellLayout n m) (plug b s x).out.value ∧
      readyFiles z.files n m b s ∧
      z.files.work ≤ v.work+(32*k+9*(m+j)+6) ∧
      z.files.space ≤ v.space+7*k := by
  obtain ⟨hit,bank,fee,cap⟩ := stepped_spec ok.1 x.edges
  obtain ⟨seen,regs,paid,room⟩ := stepped_spec ok.2 x.regs
  have edge := hit_eq (socket_lossless n)
    (fun y => ⟨y.allowed,⟨y.weight,x.base.data.residue⟩⟩) x.base
    (applyEdge (marks (2+(n+1))) (record (cellLayout n m) x.base)) (edge_eq x.base)
    m x.edges ⟨[],b⟩ 0
  refine ⟨?_,⟨bank,regs⟩,?_,?_⟩
  · have reg (a : Head) (r : Option (List Bool)) := (retireRegister_spec a r).1
    simp only [readPin,wire,hit,seen,reg,chooseEdge_eq,edge,plug]
    exact hit_eq (cell_lossless n m) id _ id (fun _ => rfl) j x.regs ⟨[],s⟩ 0
  · simp only [readPin,wire,Files.work,bankSize]
    exact (Nat.add_le_add fee paid).trans (le_of_eq (by ring))
  · simp only [readPin,wire,Files.space,bankSize]
    exact (Nat.add_le_add cap room).trans (le_of_eq (by ring))

def bypassPin (v : Files) (base edges : List Bool) : Value :=
  let a := stepped edges [] v.bank
  let z := retireBypass ⟨base,[]⟩ a.hit
  ⟨z.out.live,⟨a.data,v.regs⟩,z.work⟩

theorem bypassPin_spec (ok : readyFiles v n m b s) (x : PinWord n m j) :
    let z := bypassPin v (wire x).base (wire x).edges
    z.bits = record (cellLayout n m) (bypassScan b x).out.value ∧
      readyFiles z.files n m b s ∧
      z.files.work ≤ v.work+(32*bankSize n m+9*m+3) ∧
      z.files.space ≤ v.space+7*bankSize n m := by
  obtain ⟨hit,bank,fee,cap⟩ := stepped_spec ok.1 x.edges
  have edge := hit_eq (socket_lossless n) (fun y => ⟨y.required,x.base.data⟩)
    x.base (applySkip (record (cellLayout n m) x.base)) (skip_eq x.base) m x.edges ⟨[],b⟩ 0
  refine ⟨?_,⟨bank,ok.2⟩,?_,?_⟩
  · have skip (a : Head) (r : Option (List Bool)) := (retireBypass_spec a r).1
    simp only [bypassPin,wire,hit,skip,edge,invert_eq,bypassScan]
  · simp only [bypassPin,wire,Files.work,bankSize]
    exact (Nat.add_le_add_right fee v.regs.work).trans (le_of_eq (by ring))
  · simp only [bypassPin,wire,Files.space,bankSize]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.readPin_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.bypassPin_spec
