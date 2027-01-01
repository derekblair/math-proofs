import URMRoomPick
import URMStorageClose

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Spindle.ForkStep (turn_max)
variable {L d : ℕ} {v : Pack} {s : List Bool}

/-- The hit stack may already occupy a full row. Pushes use
its free side before increasing its physical capacity. -/
theorem prepend_cap (x t y : Head) (e : t.live = []) :
    let z := prepend x t y
    cells z.1 = max (cells t) x.live.length ∧
      cells z.2.1 = max (cells y) (y.live.length+x.live.length) := by
  let a := Spindle.turn x t
  have back := (Spindle.turn_eq a.dst y).2.2.2.1
  have bits := (Spindle.turn_eq x t).2.1
  unfold a at back
  simp only [prepend,back,turn_max,bits,e,List.length_nil,zero_add,
    List.append_nil,List.length_reverse,and_self]

theorem grow (h : Bounded L d v) (ok : linked v d ⟨[],s⟩ []) (xs : List Bool)
    (len : xs.length = d) : Bounded (L+d) d (store v xs) := by
  obtain ⟨⟨u,w,z,t,k,x,y⟩,stack⟩ := h
  obtain ⟨tmp,dst⟩ := prepend_cap ⟨xs,[]⟩ v.stack v.field.source ok.2.2.2
  have bits := (prepend_spec ⟨xs,[]⟩ v.stack v.field.source ok.2.2.2).2.1
  refine ⟨⟨?_,w.trans (Nat.le_add_right _ _),?_,t,k,x,y⟩,?_⟩ <;>
    simp only [store,dst,tmp,bits,List.length_append,len] <;> omega

theorem release (h : Bounded L d v) (ok : linked v d ⟨[],s⟩ []) (xs : List Bool)
    (len : xs.length = d) :
    let z := Spindle.ForkStep.Turn.prepend ⟨xs,[]⟩ v.stack ⟨[],[]⟩
    let q := Decision.DrainStep.emptyHead v.field.source
    Field L d {v.field with source := q.1} ∧ cells z.1 ≤ d ∧ cells z.2.1 = d := by
  obtain ⟨⟨u,w,z,t,k,x,y⟩,stack⟩ := h
  obtain ⟨tmp,dst⟩ := prepend_cap ⟨xs,[]⟩ v.stack ⟨[],[]⟩ ok.2.2.2
  obtain ⟨done,_,cap⟩ := Spindle.drain_eq v.field.source
  simp only [Decision.DrainStep.emptyHead_eq,Spindle.ForkStep.Turn.prepend_eq]
  refine ⟨⟨cap.le.trans u,w,?_,t,k,x,y⟩,?_,?_⟩
  · simp only [done,List.length_nil]; omega
  · simp only [tmp,len]; omega
  · rw [dst]; simp [cells,len]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.prepend_cap
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.grow
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.release
