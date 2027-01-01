import URMForkStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
open Forest.Stream.Returns (Head putBit getBit)

/-- The only nonempty gate path is a single AND. -/
theorem gate_path (o : Mode) (x : Bool) (s d l r : Head) :
    Path o ⟨dispatch s.live.isEmpty x o,s,d,l,r⟩ (gates o) (gates o)
      ⟨.record (emit o s.live.isEmpty x),s,d,l,r⟩ := by
  cases o with
  | copy | zero | one | last => exact Path.nil _
  | mask a =>
    have go : step (.mask a) ⟨.gate a x,s,d,l,r⟩ =
        some (1,⟨.record (a && x),s,d,l,r⟩) := rfl
    exact Path.cons go (Path.nil _)

theorem fan_cycle (o : Mode) (x : Bool) (xs f : List Bool) (d l r : Head) :
    Path o ⟨.read,⟨x::xs,f⟩,d,l,r⟩ (4+gates o) (8+gates o)
      ⟨.read,⟨xs,x::f⟩,d,putBit x l,putBit (emit o xs.isEmpty x) r⟩ := by
  let h : Head := ⟨xs,x::f⟩
  let k := putBit x l
  let y := emit o xs.isEmpty x
  have pop : step o ⟨.read,⟨x::xs,f⟩,d,l,r⟩ = some (3,⟨.mirror x,h,d,l,r⟩) := rfl
  have save : step o ⟨.mirror x,h,d,l,r⟩ = some (2,⟨.inspect x,h,d,k,r⟩) := rfl
  have test : step o ⟨.inspect x,h,d,k,r⟩ =
      some (1,⟨dispatch xs.isEmpty x o,h,d,k,r⟩) := rfl
  have push : step o ⟨.record y,h,d,k,r⟩ =
      some (2,⟨.read,h,d,k,putBit y r⟩) := rfl
  have tail := (gate_path o x h d k r).join (Path.cons push (Path.nil _))
  have tr := Path.cons pop (Path.cons save (Path.cons test tail))
  rw [show 1+(1+(1+(gates o+(1+0)))) = 4+gates o by omega,
    show 3+(2+(1+(gates o+(2+0)))) = 8+gates o by omega] at tr
  exact tr

/-- Both scratch heads may have arbitrary free sides, even
before their first push. The empty read starts restoration. -/
theorem fan_path (o : Mode) (s d l r : Head) :
    let v := fan (emit o) s l r
    Path o ⟨.read,s,d,l,r⟩ ((4+gates o)*s.live.length+1) (v.work+gates o*s.live.length)
      ⟨.restore,v.src,d,v.left,v.right⟩ := by
  obtain ⟨xs,f⟩ := s
  induction xs generalizing f l r with
  | nil =>
    have go : step o ⟨.read,⟨[],f⟩,d,l,r⟩ =
        some (1,⟨.restore,⟨[],f⟩,d,l,r⟩) := rfl
    exact Path.cons go (Path.nil _)
  | cons x xs ih =>
    let l' := putBit x l
    let r' := putBit (emit o xs.isEmpty x) r
    let v := fan (emit o) ⟨xs,x::f⟩ l' r'
    have tr := (fan_cycle o x xs f d l r).join (ih (f := x::f) (l := l') (r := r'))
    change Path o _ ((4+gates o)*(xs.length+1)+1)
      (8+v.work+gates o*(xs.length+1)) ⟨.restore,v.src,d,v.left,v.right⟩
    rw [show (4+gates o)*(xs.length+1)+1 =
          4+gates o+((4+gates o)*xs.length+1) by rw [Nat.mul_succ]; omega,
        show 8+v.work+gates o*(xs.length+1) =
          8+gates o+(v.work+gates o*xs.length) by rw [Nat.mul_succ]; omega]
    exact tr

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.gate_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.fan_cycle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.fan_path
