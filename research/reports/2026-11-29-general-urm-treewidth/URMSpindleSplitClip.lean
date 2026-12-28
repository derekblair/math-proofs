import URMSpindleSplitRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)

structure Popped where
  bit : Bool
  head : Head
  work : ℕ

def popZero (h : Head) : Popped :=
  match getBit h with
  | none => ⟨false,h,1⟩
  | some (x,q) => ⟨x,q,3⟩

theorem popZero_spec (h : Head) :
    let z := popZero h
    z.bit = h.live.headD false ∧ z.head.live = h.live.tail ∧
      z.work ≤ 3 ∧ cells z.head = cells h := by
  obtain ⟨xs,g⟩ := h
  cases xs with
  | nil => exact ⟨rfl,rfl,by decide,rfl⟩
  | cons =>
    refine ⟨rfl,rfl,le_rfl,?_⟩
    simp only [popZero,getBit,cells,List.length_cons]
    omega

structure Clip where
  flag : Head
  field : State
  work : ℕ

/-- Two observations remove the socket flags from the timer.
One observation and one push put the live bit on its own head. -/
def clip (t x : Head) : Clip :=
  let a := popZero t
  let b := popZero a.head
  let c := popZero x
  ⟨putBit c.bit ⟨[],[]⟩,
    ⟨.gather,b.head,c.head,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
    a.work+b.work+c.work+2⟩

theorem clip_spec (t x : Head) :
    let z := clip t x
    z.flag.live = [x.live.headD false] ∧
      z.field.timer.live = t.live.tail.tail ∧
      cursor z.field = ⟨[],x.live.tail⟩ ∧ z.work ≤ 11 ∧
      cells z.flag+footprint z.field = cells t+cells x+1 := by
  obtain ⟨_,a,p,g⟩ := popZero_spec t
  obtain ⟨_,b,q,h⟩ := popZero_spec (popZero t).head
  obtain ⟨flag,c,r,k⟩ := popZero_spec x
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [clip,putBit,flag]
  · simp only [clip,b,a]
  · simp only [clip,cursor,c]
  · simp only [clip]
    omega
  · have blank : cells ⟨[],[]⟩ = 0 := rfl
    have one (v : Bool) : cells (putBit v ⟨[],[]⟩) = 1 := rfl
    simp only [clip,footprint,one,h,g,k,blank]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.popZero_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.clip_spec
