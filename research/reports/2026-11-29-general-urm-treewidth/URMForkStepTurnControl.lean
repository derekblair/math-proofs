import URMForkStepTurnSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
open Forest.Stream.Returns (Head putBit getBit)

/-- Only the role bit and the four locations of a single turn
are needed. The fourth head stays blank across the switch. -/
def allowed (s : Stage) := s.data.left = idle ∧ s.data.pc ∈ controls

theorem attach_allowed (a : Bool) (u : Frame) (left : u.left = idle)
    (ok : u.pc ∈ controls) : allowed (attach a u) := by
  cases c : u.pc with
  | done => cases a <;> simp [allowed,attach,c,rotate,left,controls]
  | read | mirror | inspect | gate | record | restore | returnBit | collect | give =>
    simp only [attach,c]
    exact ⟨left,ok⟩

theorem tick_allowed {s v : Stage} {p : ℕ} (go : tick s = some (p,v))
    (ok : allowed s) : allowed v := by
  cases e : step .copy s.data with
  | none => simp only [tick,e] at go <;> cases go
  | some pair =>
    obtain ⟨q,u⟩ := pair
    simp only [tick,e] at go
    cases go
    obtain ⟨_,same,pc⟩ := turn_step e ok.2
    exact attach_allowed _ _ (same.trans ok.1) pc

theorem pair_prefix (i : ℕ) (s : Stage) (ok : allowed s) : allowed (observePair i s) := by
  induction i generalizing s with
  | zero => exact ok
  | succ i ih =>
    cases e : tick s with
    | none => simpa only [observePair,e] using ok
    | some pair =>
      obtain ⟨p,v⟩ := pair
      simp only [observePair,e]
      exact ih v (tick_allowed e ok)

theorem prepend_control (x t d : Head) (i : ℕ) :
    controls.length = 4 ∧ allowed (observePair i (beginPair x t d)) :=
  ⟨rfl,pair_prefix i _ (by simp [allowed,beginPair,controls])⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.attach_allowed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.tick_allowed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.pair_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.prepend_control
