import URMForkStepFan

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
open Forest.Stream.Returns (Head putBit getBit)

theorem restore_path (o : Mode) (s d l r : Head) :
    let a := turn l s
    Path o ⟨.restore,s,d,l,r⟩ (2*l.live.length+1) a.work
      ⟨.collect,a.dst,d,a.src,r⟩ := by
  obtain ⟨xs,f⟩ := l
  induction xs generalizing s f with
  | nil =>
    have go : step o ⟨.restore,s,d,⟨[],f⟩,r⟩ =
        some (1,⟨.collect,s,d,⟨[],f⟩,r⟩) := rfl
    exact Path.cons go (Path.nil _)
  | cons x xs ih =>
    let h : Head := ⟨xs,x::f⟩
    let a := turn h (putBit x s)
    have pop : step o ⟨.restore,s,d,⟨x::xs,f⟩,r⟩ =
        some (3,⟨.returnBit x,s,d,h,r⟩) := rfl
    have push : step o ⟨.returnBit x,s,d,h,r⟩ =
        some (2,⟨.restore,putBit x s,d,h,r⟩) := rfl
    change Path o _ (2*(xs.length+1)+1) (5+a.work) ⟨.collect,a.dst,d,a.src,r⟩
    rw [show 2*(xs.length+1)+1 = 1+(1+(2*xs.length+1)) by omega,
      show 5+a.work = 3+(2+a.work) by omega]
    exact Path.cons pop (Path.cons push (ih (s := putBit x s) (f := x::f)))

theorem collect_path (o : Mode) (s d l r : Head) :
    let b := turn r d
    Path o ⟨.collect,s,d,l,r⟩ (2*r.live.length+1) b.work
      ⟨.done,s,b.dst,l,b.src⟩ := by
  obtain ⟨xs,f⟩ := r
  induction xs generalizing d f with
  | nil =>
    have go : step o ⟨.collect,s,d,l,⟨[],f⟩⟩ =
        some (1,⟨.done,s,d,l,⟨[],f⟩⟩) := rfl
    exact Path.cons go (Path.nil _)
  | cons x xs ih =>
    let h : Head := ⟨xs,x::f⟩
    let b := turn h (putBit x d)
    have pop : step o ⟨.collect,s,d,l,⟨x::xs,f⟩⟩ =
        some (3,⟨.give x,s,d,l,h⟩) := rfl
    have push : step o ⟨.give x,s,d,l,h⟩ =
        some (2,⟨.collect,s,putBit x d,l,h⟩) := rfl
    change Path o _ (2*(xs.length+1)+1) (5+b.work) ⟨.done,s,b.dst,l,b.src⟩
    rw [show 2*(xs.length+1)+1 = 1+(1+(2*xs.length+1)) by omega,
      show 5+b.work = 3+(2+b.work) by omega]
    exact Path.cons pop (Path.cons push (ih (d := putBit x d) (f := x::f)))

def start (s : Head) (g l r : List Bool) : Frame := ⟨.read,s,⟨[],g⟩,⟨[],l⟩,⟨[],r⟩⟩

def finish (z : Forked) : Frame := ⟨.done,z.kept,z.made,z.left,z.right⟩

/-- Exact agreement on all four heads, including their stale
cells. The last term charges the gates absent from forkHeads. -/
theorem fork_path (o : Mode) (s : Head) (g l r : List Bool) :
    let z := forkHeads (emit o) s g l r
    Path o (start s g l r) ((8+gates o)*s.live.length+3)
      (z.work+gates o*s.live.length) (finish z) := by
  let d : Head := ⟨[],g⟩
  let v := fan (emit o) s ⟨[],l⟩ ⟨[],r⟩
  let a := turn v.left v.src
  let b := turn v.right d
  have tr := ((fan_path o s d ⟨[],l⟩ ⟨[],r⟩).join
    (restore_path o v.src d v.left v.right)).join (collect_path o a.dst d a.src v.right)
  obtain ⟨_,u,w,_,_,_⟩ := fan_spec (emit o) s ⟨[],l⟩ ⟨[],r⟩
  have hl : v.left.live.length = s.live.length := by
    simp only [v,u,List.append_nil,List.length_reverse]
  have hr : v.right.live.length = s.live.length := by
    simp only [v,w,List.append_nil,List.length_reverse,image_length]
  change Path o (start s g l r) ((8+gates o)*s.live.length+3)
    (v.work+a.work+b.work+gates o*s.live.length) _
  rw [show (8+gates o)*s.live.length+3 =
        (4+gates o)*s.live.length+1+(2*v.left.live.length+1)+(2*v.right.live.length+1)
          by simp only [hl,hr,add_mul]; omega,
      show v.work+a.work+b.work+gates o*s.live.length =
        v.work+gates o*s.live.length+a.work+b.work by omega]
  exact tr

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.restore_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.collect_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.fork_path
