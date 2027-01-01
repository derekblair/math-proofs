import URMRawBill
import URMSpindleFork

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Two turns reuse the empty hit stack. The destination may
already hold the entire register file. -/
def prepend (x tmp dst : Head) : Head × Head × ℕ :=
  let a := Spindle.turn x tmp
  let b := Spindle.turn a.dst dst
  (b.src,b.dst,a.work+b.work)

theorem prepend_spec (x tmp dst : Head) (empty : tmp.live = []) :
    let z := prepend x tmp dst
    z.1.live = [] ∧ z.2.1.live = x.live ++ dst.live ∧
      z.2.2 = 10*x.live.length+2 ∧
      cells z.1 ≤ cells tmp+x.live.length ∧
      cells z.2.1 ≤ cells dst+x.live.length := by
  obtain ⟨_,a,b,_,c⟩ := Spindle.turn_eq x tmp
  rw [empty,List.append_nil] at a
  obtain ⟨done,out,fee,space,cap⟩ := Spindle.turn_eq (Spindle.turn x tmp).dst dst
  rw [a,List.reverse_reverse] at out
  rw [a,List.length_reverse] at fee cap
  refine ⟨done,out,?_,space.le.trans c,cap⟩
  simp only [prepend,b,fee]
  omega

def store (v : Pack) (xs : List Bool) : Pack :=
  let a := prepend ⟨xs,[]⟩ v.stack v.field.source
  ⟨{v.field with source := a.2.1},a.1,v.work+a.2.2⟩

theorem store_spec {v : Pack} {d : ℕ} {s : List Bool}
    (ok : linked v d ⟨[],s⟩ []) (xs : List Bool) :
    linked (store v xs) d ⟨[],xs ++ s⟩ [] ∧
      (store v xs).work = v.work+(10*xs.length+2) ∧
      size (store v xs) ≤ size v+2*xs.length := by
  obtain ⟨armed,clock,pos,empty⟩ := ok
  have src := congrArg Cursor.src pos
  have saved := congrArg Cursor.saved pos
  dsimp only [Spindle.cursor] at src saved
  obtain ⟨done,out,fee,tmp,dst⟩ := prepend_spec ⟨xs,[]⟩ v.stack v.field.source empty
  rw [src] at out
  refine ⟨⟨armed,clock,?_,done⟩,?_,?_⟩
  · simp only [store,Spindle.cursor,saved,out]
  · simp only [store,fee]
  · simp only [store,size,Spindle.footprint]
    dsimp only at tmp dst
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.prepend_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.store_spec
