import URMRoomField

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

variable {L d : ℕ} {s : Spindle.State} {w q : Head} {b l a : Bool}

theorem live (h : Head) : h.live.length ≤ cells h := Nat.le_add_right _ _

theorem empty {h : Head} (e : getBit h = none) : h.live = [] := by
  obtain ⟨xs,f⟩ := h
  cases xs with
  | nil => rfl
  | cons => cases e

theorem beginRow (cap : Field L d s) (ready : Spindle.armed s) : Row L d s := by
  obtain ⟨ph,k,x,y⟩ := ready
  have t := (live s.timer).trans cap.timer
  refine ⟨cap,?_,?_,?_⟩
  · simpa only [k,List.length_nil,add_zero] using t
  · simpa only [pending,x,y,List.length_nil,add_zero] using t
  · simp only [Spindle.orderly,ph]

theorem restart (row : Row L d s) (done : s.phase = .done)
    (e : getBit s.ordered = none) :
    Field L d (Spindle.restart s s.ordered) ∧ Spindle.armed (Spindle.restart s s.ordered) := by
  have clear := row.phase
  simp only [Spindle.orderly,done] at clear
  obtain ⟨u,v,z,t,k,x,y⟩ := row.cap
  exact ⟨⟨u,v,z,k,t,x,y⟩,rfl,clear.1,clear.2,empty e⟩

/-- While copying the unique hit, each pending bit reserves
one place on the hit stack. With the lock open the stack is empty. -/
structure Reading (L d : ℕ) (l a : Bool) (s : Spindle.State) (w : Head) : Prop where
  row : Row L d s
  cap : cells w ≤ d
  unlocked : l = false → w.live = []
  locked : a = true → l = true
  room : a = true → pending s+w.live.length ≤ d

theorem enter (cap : Field L d s) (ready : Spindle.armed s) (stack : cells w ≤ d)
    (free : l = false → w.live = []) (b : Bool) :
    Reading L d (l || b) (b && !l) s w := by
  have row := beginRow cap ready
  refine ⟨row,stack,?_,?_,?_⟩
  · cases l <;> cases b <;> simp_all
  · cases l <;> cases b <;> simp
  · have width := row.width
    cases l <;> cases b <;> simp_all

theorem Reading.step (h : Reading L d l a s w) :
    Reading L d l a (Spindle.step s) w := by
  obtain ⟨row,eq⟩ := h.row.step
  exact ⟨row,h.cap,h.unlocked,h.locked,by rw [eq]; exact h.room⟩

theorem Row.release (h : Row L d s) (e : getBit s.ordered = some (b,q)) :
    Row L d {s with ordered := q} ∧ pending {s with ordered := q}+1 = pending s := by
  obtain ⟨cap,len⟩ := pop e
  have ph : Spindle.orderly {s with ordered := q} := by
    have a := h.phase
    unfold Spindle.orderly at a ⊢
    exact a
  have eq : pending {s with ordered := q}+1 = pending s := by
    simp only [pending,add_assoc,len]
  obtain ⟨u,v,z,t,k,x,y⟩ := h.cap
  have old := h.width
  exact ⟨⟨⟨u,v,z,t,k,x,cap.le.trans y⟩,h.clock,by omega,ph⟩,eq⟩

theorem keep (h : Reading L d l true s w) (e : getBit s.ordered = some (b,q)) :
    Reading L d l true {s with ordered := q} (putBit b w) := by
  obtain ⟨row,eq⟩ := h.row.release e
  have bound := h.room rfl
  have lock := h.locked rfl
  refine ⟨row,push b h.cap (by omega),by simp [lock],h.locked,?_⟩
  intro _
  simp only [putBit,List.length_cons]
  omega

theorem discard (h : Reading L d l false s w) (e : getBit s.ordered = some (b,q)) :
    Reading L d l false {s with ordered := q} w :=
  ⟨(h.row.release e).1,h.cap,h.unlocked,h.locked,by simp⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.live
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.empty
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.beginRow
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.restart
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.enter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Reading.step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Row.release
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.keep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.discard
