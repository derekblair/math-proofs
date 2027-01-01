import URMNeedleRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle
open Forest.Stream.Returns (Head putBit getBit)

/-- Two credits at hold pay for holding and later delivery. -/
def potential (x : Frame) :=
  let h := x.data.held.live.length
  let j := 4*x.data.timer.live.length+h
  match x.pc with
  | .clock => j
  | .renew => j+4
  | .read | .save _ => j+3
  | .hold _ => j+2
  | .deliver => h
  | .send _ => h+1
  | .stop => 0

def total (x : Frame) := footprint x.data+potential x

theorem nonincrease (x : Frame) : total (tick x).2 ≤ total x := by
  obtain ⟨p,s,⟨t,g⟩,⟨r,f⟩,w,k,⟨u,l⟩,y⟩ := x
  cases p with
  | stop => exact le_rfl
  | clock =>
    cases t <;> simp only [tick,getBit,total,footprint,cells,potential,List.length_cons,
      List.length_nil] <;> omega
  | read =>
    cases r <;> simp only [tick,getBit,total,footprint,cells,potential,List.length_cons] <;> omega
  | deliver =>
    cases u <;> simp only [tick,getBit,total,footprint,cells,potential,List.length_cons,
      List.length_nil] <;> omega
  | renew | save | hold | send =>
    simp only [tick,putBit,total,footprint,cells,potential,List.length_cons,List.length_tail] <;>
      omega

def after : ℕ → Frame → Frame
  | 0, x => x
  | j+1, x => after j (tick x).2

theorem prefix_space (j : ℕ) (x : Frame) : footprint (after j x).data ≤ total x := by
  induction j generalizing x with
  | zero => exact Nat.le_add_right _ _
  | succ j ih => exact (ih (tick x).2).trans (nonincrease x)

theorem stopped (j : ℕ) (x : Frame) (hj : rank x ≤ j) : (after j x).pc = .stop := by
  induction j generalizing x with
  | zero =>
    by_contra bad
    change x.pc ≠ .stop at bad
    have h := tick_lt x bad
    omega
  | succ j ih =>
    by_cases h : x.pc = .stop
    · have e : (tick x).2 = x := by simp only [tick,h]
      have z : rank x = 0 := by simp only [rank,h]
      rw [after,e]
      exact ih x (by omega)
    · have a := tick_lt x h
      exact ih (tick x).2 (by omega)

theorem field (s : State) (h : armed s) (i : ℕ) :
    (after (7*s.timer.live.length+2) (start s)).pc = .stop ∧
    footprint (after i (start s)).data ≤ footprint s+4*s.timer.live.length := by
  obtain ⟨p,_,u,_⟩ := h
  refine ⟨stopped _ _ ?_,?_⟩
  · simp [start,p,rank,u]
  · simpa [start,p,total,potential,u] using prefix_space i (start s)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle.nonincrease
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle.prefix_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle.stopped
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle.field
