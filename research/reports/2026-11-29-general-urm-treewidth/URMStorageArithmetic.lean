import URMStoragePorts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

theorem replaceScore_le {n m : ℕ} (x : Cell n m) (row : List Bool)
    (len : row.length = 2+(n+1)) :
    let u := marks (2+(n+1))
    let p := replaceScore u (record (cellLayout n m) x) row
    forkFee u.length+p.2 ≤ splitFee (2+(n+1))+(12*cellBits n m+4)+2*(3*cellBits n m+1) := by
  have h := (replaceScore_spec (marks (2+(n+1))) (record (cellLayout n m) x)
    row).2
  have a := cell_ge n m
  simp only [score_timer,Extent.marks_length,List.length_tail,len,parts_eq,
    splitCell,List.length_cons,List.length_nil,List.length_ofFn] at h
  simp only [Extent.marks_length,splitFee]
  omega

/-- Count both operand splits and the two reassemblies. The
core and the switch retain their own serial accounts. -/
def arithmetic (u : List Bool) (a : Bool) (xs ys : List Bool) :
    (List Bool × List Bool) × ℕ :=
  let x := Spindle.scoreHeads ⟨u,[]⟩ ⟨xs,[]⟩
  let y := Spindle.scoreHeads x.socket ⟨ys,[]⟩
  let z := operate (Spindle.strips x.output) (Spindle.strips y.output)
  let b := assemble z.best
  let p := assemble z.prod
  ((mixWords a b.1.live p.1.live,y.socket.live),x.work+y.work+b.2+p.2)

theorem arithmetic_eq (u : List Bool) (a : Bool) (xs ys : List Bool) :
    (arithmetic u a xs ys).1 = combine u a xs ys := by
  obtain ⟨tx,x,_⟩ := Spindle.scoreHeads_spec ⟨u,[]⟩ ⟨xs,[]⟩
  obtain ⟨ty,y,_⟩ := Spindle.scoreHeads_spec ⟨u,[]⟩ ⟨ys,[]⟩
  have h (s : Strips) := (assemble_spec s).1
  simp only [arithmetic,tx,ty,x,y,h,combine,duplicate_eq]

theorem arithmetic_le {n m : ℕ} (a : Bool) (x y : Cell n m) :
    (arithmetic (marks (2+(n+1))) a (record (cellLayout n m) x)
      (record (cellLayout n m) y)).2 ≤ 2*splitFee (2+(n+1))+2*(12*cellBits n m+4) := by
  let u : Head := ⟨marks (2+(n+1)),[]⟩
  obtain ⟨tx,l,_,_,_,f,_⟩ := Spindle.scoreHeads_spec u ⟨record (cellLayout n m) x,[]⟩
  obtain ⟨_,r,_,_,_,g,_⟩ := Spindle.scoreHeads_spec u ⟨record (cellLayout n m) y,[]⟩
  have h (s : Strips) := (assemble_spec s).2
  have d := cell_ge n m
  unfold u at tx l r f g
  simp only [Extent.marks_length] at f g
  simp only [arithmetic,tx,l,r,parts_eq,operate_eq,h]
  simp only [splitCell,List.length_cons,List.length_nil,List.length_ofFn]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.replaceScore_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.arithmetic_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.arithmetic_le
