import URMSpindleReuse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

structure Transfer where
  src : Head
  dst : Head
  work : ℕ

/-- Turn a stack onto another to exhaustion. The live list is
the recursion argument. Released bits stay on the free side. -/
def pour : List Bool → List Bool → Head → Transfer
  | [], f, w => ⟨⟨[],f⟩,w,1⟩
  | b::bs, f, w =>
    let z := pour bs (b::f) (putBit b w)
    {z with work := 5+z.work}

def turn (r w : Head) := pour r.live r.free w

theorem turn_step (r w : Head) :
    turn r w =
      match getBit r with
      | none => Transfer.mk r w 1
      | some (b,q) =>
        let z := turn q (putBit b w)
        {z with work := 5+z.work} := by
  obtain ⟨r,f⟩ := r
  cases r <;> rfl

theorem turn_eq (r w : Head) :
    let z := turn r w
    z.src.live = [] ∧ z.dst.live = r.live.reverse ++ w.live ∧
      z.work = 5*r.live.length+1 ∧ cells z.src = cells r ∧
      cells z.dst ≤ cells w+r.live.length := by
  obtain ⟨xs,f⟩ := r
  induction xs generalizing f w with
  | nil => exact ⟨rfl,rfl,rfl,rfl,le_rfl⟩
  | cons b xs ih =>
    obtain ⟨a,c,d,e,g⟩ := ih (f := b::f) (w := putBit b w)
    refine ⟨a,?_,?_,?_,?_⟩
    · change (turn ⟨xs,b::f⟩ (putBit b w)).dst.live = (b::xs).reverse ++ w.live
      rw [c,List.reverse_cons,List.append_assoc,List.singleton_append] <;> rfl
    · change 5+(turn ⟨xs,b::f⟩ (putBit b w)).work = 5*(xs.length+1)+1
      rw [d]
      omega
    · exact e.trans (by simp only [cells,List.length_cons]; omega)
    · exact g.trans (by simp only [cells,putBit,List.length_tail,List.length_cons]; omega)

/-- At any pause, retain the space for one future push per live
source bit. -/
def turnPrefix : ℕ → Head → Head → Head × Head
  | 0, r, w => (r,w)
  | j+1, r, w =>
    match getBit r with
    | none => (r,w)
    | some (b,q) => turnPrefix j q (putBit b w)

theorem turn_space (j : ℕ) (r w : Head) :
    let z := turnPrefix j r w
    cells z.1+cells z.2 ≤ cells r+cells w+r.live.length := by
  induction j generalizing r w with
  | zero => exact Nat.le_add_right _ _
  | succ j ih =>
    obtain ⟨xs,f⟩ := r
    cases xs with
    | nil => exact le_rfl
    | cons b xs =>
      refine (ih ⟨xs,b::f⟩ (putBit b w)).trans ?_
      simp only [cells,putBit,List.length_tail,List.length_cons]
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.turn_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.turn_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.turn_space
