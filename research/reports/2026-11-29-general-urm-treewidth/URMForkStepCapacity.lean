import URMForkStepUse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
open Forest.Stream.Returns (Head putBit getBit)

/-- A monotone run of pushes reuses all vacant cells before
extending the tape. -/
theorem turn_max (s d : Head) :
    cells (turn s d).dst = max (cells d) (d.live.length+s.live.length) := by
  obtain ⟨xs,f⟩ := s
  induction xs generalizing f d with
  | nil =>
    change cells d = max (cells d) (d.live.length+0)
    unfold cells
    omega
  | cons x xs ih =>
    refine (ih (f := x::f) (d := putBit x d)).trans ?_
    simp only [cells,putBit,List.length_cons,List.length_tail]
    omega

theorem fan_max (f : Bool → Bool → Bool) (s l r : Head) :
    let v := fan f s l r
    cells v.left = max (cells l) (l.live.length+s.live.length) ∧
      cells v.right = max (cells r) (r.live.length+s.live.length) := by
  obtain ⟨xs,g⟩ := s
  induction xs generalizing g l r with
  | nil =>
    change cells l = max (cells l) (l.live.length+0) ∧
      cells r = max (cells r) (r.live.length+0)
    unfold cells
    constructor <;> omega
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih (g := x::g) (l := putBit x l) (r := putBit (f xs.isEmpty x) r)
    refine ⟨a.trans ?_,b.trans ?_⟩ <;>
      simp only [cells,putBit,List.length_cons,List.length_tail] <;> omega

/-- Componentwise final capacities. Both empty scratch heads
still occupy their full tapes, ready for the next call. -/
theorem fork_max (f : Bool → Bool → Bool) (s : Head) (g l r : List Bool) :
    let z := forkHeads f s g l r
    cells z.kept = cells s ∧ cells z.made = max g.length s.live.length ∧
      cells z.left = max l.length s.live.length ∧ cells z.right = max r.length s.live.length := by
  let v := fan f s ⟨[],l⟩ ⟨[],r⟩
  have back := (forkHeads_spec f s g l r).1
  obtain ⟨_,_,bits,_,_,_⟩ := fan_spec f s ⟨[],l⟩ ⟨[],r⟩
  obtain ⟨u,w⟩ := fan_max f s ⟨[],l⟩ ⟨[],r⟩
  have a := (turn_eq v.left v.src).2.2.2.1
  have b := (turn_eq v.right ⟨[],g⟩).2.2.2.1
  refine ⟨congrArg cells back,?_,a.trans ?_,b.trans ?_⟩
  · change cells (turn v.right ⟨[],g⟩).dst = _
    rw [turn_max]
    simp only [v,cells,bits,List.append_nil,List.length_nil,zero_add,
      List.length_reverse,image_length]
  · simpa only [cells,List.length_nil,zero_add] using u
  · simpa only [cells,List.length_nil,zero_add] using w

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.turn_max
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.fan_max
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.fork_max
