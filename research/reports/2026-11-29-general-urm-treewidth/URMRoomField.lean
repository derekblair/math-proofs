import URMStorageControlPick

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

variable {L d : ℕ} {s : Spindle.State}

/-- Include the released suffix of every head. The two file
heads share one live word. The other four heads are bounded
by the row width separately, including both timer roles. -/
structure Field (L d : ℕ) (s : Spindle.State) : Prop where
  src : cells s.source ≤ L
  back : cells s.saved ≤ L
  total : s.source.live.length+s.saved.live.length ≤ L
  timer : cells s.timer ≤ d
  renewed : cells s.renewed ≤ d
  held : cells s.held ≤ d
  ordered : cells s.ordered ≤ d

def pending (s : Spindle.State) :=
  s.timer.live.length+s.held.live.length+s.ordered.live.length

/-- During a row, reserve both unread marks and undelivered bits. -/
structure Row (L d : ℕ) (s : Spindle.State) : Prop where
  cap : Field L d s
  clock : s.timer.live.length+s.renewed.live.length ≤ d
  width : pending s ≤ d
  phase : Spindle.orderly s

theorem push {h : Head} (b : Bool) (cap : cells h ≤ d) (room : h.live.length < d) :
    cells (putBit b h) ≤ d := by
  simp only [cells,putBit,List.length_cons,List.length_tail] at cap ⊢
  omega

theorem pop {h q : Head} {b : Bool} (e : getBit h = some (b,q)) :
    cells q = cells h ∧ q.live.length+1 = h.live.length := by
  obtain ⟨xs,f⟩ := h
  cases xs with
  | nil => cases e
  | cons =>
    simp only [getBit] at e
    cases e
    simp only [cells,List.length_cons]
    omega

theorem Field.space (a : Field L d s) : Spindle.footprint s ≤ 2*L+4*d := by
  obtain ⟨src,back,total,timer,renew,held,out⟩ := a
  unfold Spindle.footprint
  omega

theorem sample {r w : Head} (a : cells r ≤ L) (b : cells w ≤ L)
    (c : r.live.length+w.live.length ≤ L) :
    let z := Spindle.sample r w
    cells z.2.1 ≤ L ∧ cells z.2.2 ≤ L ∧ z.2.1.live.length+z.2.2.live.length ≤ L := by
  obtain ⟨xs,f⟩ := r
  cases xs with
  | nil => exact ⟨a,b,c⟩
  | cons x xs =>
    simp only [Spindle.sample,getBit,cells,putBit,List.length_tail,List.length_cons] at *
    exact ⟨by omega,by omega,by omega⟩

theorem Row.step (a : Row L d s) :
    Row L d (Spindle.step s) ∧ pending (Spindle.step s) = pending s := by
  have ord := Spindle.orderly_step s a.phase
  obtain ⟨⟨src,back,total,clock,renew,held,out⟩,tim,wide,_⟩ := a
  obtain ⟨p,⟨c,f⟩,r,w,k,⟨x,h⟩,y⟩ := s
  cases p with
  | done => exact ⟨⟨⟨src,back,total,clock,renew,held,out⟩,tim,wide,ord⟩,rfl⟩
  | gather =>
    cases c with
    | nil => exact ⟨⟨⟨src,back,total,clock,renew,held,out⟩,tim,wide,ord⟩,rfl⟩
    | cons =>
      obtain ⟨u,v,z⟩ := sample src back total
      refine ⟨⟨⟨u,v,z,?_,?_,?_,out⟩,?_,?_,ord⟩,?_⟩ <;>
        simp only [pending,Spindle.step,getBit,putBit,cells,List.length_tail,
          List.length_cons] at clock renew held tim wide ⊢ <;> omega
  | deliver =>
    cases x with
    | nil => exact ⟨⟨⟨src,back,total,clock,renew,held,out⟩,tim,wide,ord⟩,rfl⟩
    | cons =>
      refine ⟨⟨⟨src,back,total,clock,renew,?_,?_⟩,tim,?_,ord⟩,?_⟩ <;>
        simp only [pending,Spindle.step,getBit,putBit,cells,List.length_tail,
          List.length_cons] at held out wide ⊢ <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.push
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.pop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Field.space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.sample
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.Row.step
