import URMSpindleTurn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)

/-- The original and its image are accumulated on separate heads.
The eighth unit in a successful round tests the new source top
for the tail flag. A caller pays separately for evaluating f. -/
structure Fan where
  src : Head
  left : Head
  right : Head
  work : ℕ

def fanBits (f : Bool → Bool → Bool) :
    List Bool → List Bool → Head → Head → Fan
  | [], g, l, r => ⟨⟨[],g⟩,l,r,1⟩
  | x::xs, g, l, r =>
    let z := fanBits f xs (x::g) (putBit x l) (putBit (f xs.isEmpty x) r)
    {z with work := 8+z.work}

def fan (f : Bool → Bool → Bool) (s l r : Head) :=
  fanBits f s.live s.free l r

theorem fan_step (f : Bool → Bool → Bool) (s l r : Head) :
    fan f s l r =
      match getBit s with
      | none => Fan.mk s l r 1
      | some (b,h) =>
        let z := fan f h (putBit b l) (putBit (f h.live.isEmpty b) r)
        {z with work := 8+z.work} := by
  obtain ⟨xs,g⟩ := s
  cases xs <;> rfl

theorem fan_spec (f : Bool → Bool → Bool) (s l r : Head) :
    let z := fan f s l r
    z.src = ⟨[],s.live.reverse ++ s.free⟩ ∧
      z.left.live = s.live.reverse ++ l.live ∧
      z.right.live = (image f s.live).reverse ++ r.live ∧
      z.work = 8*s.live.length+1 ∧
      cells z.left ≤ cells l+s.live.length ∧
      cells z.right ≤ cells r+s.live.length := by
  obtain ⟨xs,g⟩ := s
  induction xs generalizing g l r with
  | nil => exact ⟨rfl,rfl,rfl,rfl,le_rfl,le_rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,c,d,e,h⟩ := ih (g := x::g) (l := putBit x l)
      (r := putBit (f xs.isEmpty x) r)
    refine ⟨a.trans ?_,b.trans ?_,c.trans ?_,?_,e.trans ?_,h.trans ?_⟩
    · simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    · simp only [putBit,List.reverse_cons,List.append_assoc,List.singleton_append]
    · simp only [image,putBit,List.reverse_cons,List.append_assoc,List.singleton_append]
    · change 8+(fan f ⟨xs,x::g⟩ (putBit x l) (putBit (f xs.isEmpty x) r)).work =
        8*(xs.length+1)+1
      rw [d]
      omega
    · simp only [cells,putBit,List.length_cons,List.length_tail]
      omega
    · simp only [cells,putBit,List.length_cons,List.length_tail]
      omega

/-- The left turn writes precisely the cells vacated in the fan. -/
theorem turn_back (xs g w h : List Bool) :
    (turn ⟨xs,g⟩ ⟨w,xs ++ h⟩).dst = ⟨xs.reverse ++ w,h⟩ := by
  induction xs generalizing g w with
  | nil => rfl
  | cons b xs ih =>
    change (turn ⟨xs,b::g⟩ ⟨b::w,xs ++ h⟩).dst = _
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.fan_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.fan_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.turn_back
