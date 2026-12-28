import URMForkStepTurnRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
open Forest.Stream.Returns (Head putBit getBit)

theorem attach_size (a : Bool) (v : Frame) : size (attach a v).data = size v := by
  cases e : v.pc <;> cases a <;> simp [attach,e,rotate,size] <;> omega

theorem tick_grows {s v : Stage} {p : ℕ} (go : tick s = some (p,v)) :
    size s.data ≤ size v.data := by
  cases e : step .copy s.data with
  | none => simp only [tick,e] at go <;> cases go
  | some pair =>
    obtain ⟨q,u⟩ := pair
    simp only [tick,e] at go
    cases go
    rw [attach_size]
    exact grows e

def observePair : ℕ → Stage → Stage
  | 0, s => s
  | j+1, s =>
    match tick s with
    | none => s
    | some (_,v) => observePair j v

theorem Route.peak {s v : Stage} {j p : ℕ} (tr : Route s j p v)
    (halt : tick v = none) (i : ℕ) : size (observePair i s).data ≤ size v.data := by
  revert i
  revert halt
  induction tr with
  | nil =>
    intro halt i
    cases i <;> simp only [observePair,halt,le_refl]
  | cons go _ ih =>
    intro halt i
    cases i with
    | zero => exact (tick_grows go).trans (ih halt 0)
    | succ i => simp only [observePair,go]; exact ih halt i

theorem Route.end_eq {s v : Stage} {j p : ℕ} (tr : Route s j p v) :
    observePair j s = v := by
  induction tr with
  | nil => rfl
  | cons go _ ih =>
    rw [add_comm 1]
    simp only [observePair,go]
    exact ih

def pairCapacity (x t d : Head) :=
  cells x+max (cells t) x.live.length+max (cells d) (d.live.length+x.live.length)

theorem pair_size (x t d : Head) (empty : t.live = []) :
    let a := turn x t
    let b := turn a.dst d
    size (endPair a b).data = pairCapacity x t d := by
  have len := (turn_eq x t).2.1
  rw [empty,List.append_nil] at len
  have h : cells idle = 0 := rfl
  simp only [size,endPair,h,(turn_eq x t).2.2.2.1,
    (turn_eq (turn x t).dst d).2.2.2.1,turn_max,len,List.length_reverse,
    empty,List.length_nil,zero_add,pairCapacity]
  omega

/-- Peak space includes the whole vacated input even on the
last action. Both other heads can start with stale cells. -/
theorem prepend_room (x t d : Head) (empty : t.live = []) :
    (∀ i, size (observePair i (beginPair x t d)).data ≤ pairCapacity x t d) ∧
      size (observePair (4*x.live.length+2) (beginPair x t d)).data = pairCapacity x t d := by
  have tr := pair_path x t d
  have eq := pair_size x t d empty
  refine ⟨fun i => (tr.peak rfl i).trans eq.le,?_⟩
  have len := (turn_eq x t).2.1
  rw [empty,List.append_nil] at len
  have out := tr.end_eq
  rw [len,List.length_reverse,
    show 2*x.live.length+1+(2*x.live.length+1) = 4*x.live.length+2 by omega] at out
  rw [out]
  exact eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.attach_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.tick_grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.Route.peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.Route.end_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.pair_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.prepend_room
