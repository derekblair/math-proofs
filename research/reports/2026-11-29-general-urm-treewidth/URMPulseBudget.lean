import URMPulseRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
open Routing
variable {m : ℕ}

theorem down_floor (p : Test m) (es : List (Fin m)) (q d : Bus m) (x : Bus (m+1)) :
    es.length*(6*m) ≤ (down p es q d x).out.gates := by
  induction es generalizing q d x with
  | nil => simp
  | cons i es ih =>
    let b := balance x (p q (patchBit i false d)).out.value
    let s := turn i b.value.2 q d
    have f := ih s.value.1 s.value.2 b.value.1
    simp only [down,List.length_cons,Nat.succ_mul,s,b,turn_gates] at f ⊢
    omega

theorem up_floor (p : Test m) (es : List (Fin m)) (q d x : Bus m) :
    es.length*(6*m) ≤ (up p es q d x).out.gates := by
  induction es generalizing q d with
  | nil => simp
  | cons i es ih =>
    let s := turn i (x i) q d
    have f := ih s.value.1 s.value.2
    simp only [up,List.length_cons,Nat.succ_mul,s,turn_gates] at f ⊢
    omega

/-- Empty input still constructs and releases the marker. -/
theorem fee_le {g : ℕ} (h : m*(6*m) ≤ g) :
    cost m+4*m ≤ 4*g+4 := by
  have square : m ≤ m*m := by
    cases m with
    | zero => exact le_rfl
    | succ j => exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.succ_pos _)
  have eq : cost m+4*m = 11*(m*m)+12*m+4 := by unfold cost; ring
  rw [eq]
  rw [show m*(6*m) = 6*(m*m) by ring] at h
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.down_floor
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.up_floor
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Pulse.fee_le
