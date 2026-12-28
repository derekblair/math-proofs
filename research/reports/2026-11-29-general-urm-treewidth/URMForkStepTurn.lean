import URMForkStepSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
open Forest.Stream.Returns (Head putBit getBit)

/-- Enter the return loop directly. The kept and left slots
can hold inactive heads and need no cells on a standalone turn. -/
def idle : Head := ⟨[],[]⟩

def entry (x d : Head) : Frame := ⟨.collect,idle,d,idle,x⟩

def exit (v : Transfer) : Frame := ⟨.done,idle,v.dst,idle,v.src⟩

theorem turn_path (x d : Head) :
    Path .copy (entry x d) (2*x.live.length+1) (turn x d).work (exit (turn x d)) :=
  collect_path .copy idle d idle x

theorem run_turn (x d : Head) :
    run .copy (entry x d) 0 0 = (exit (turn x d),2*x.live.length+1,5*x.live.length+1) := by
  have paid := (turn_eq x d).2.2.1
  simpa only [zero_add,paid] using (turn_path x d).run_eq rfl 0 0

def transfer (x d : Head) : Transfer :=
  let v := run .copy (entry x d) 0 0
  ⟨v.1.right,v.1.made,v.2.2⟩

theorem transfer_eq (x d : Head) : transfer x d = turn x d := by
  rw [transfer,run_turn,← (turn_eq x d).2.2.1] <;> rfl

def controls : List Point := [.collect,.give false,.give true,.done]

theorem turn_step {s v : Frame} {p : ℕ} (go : step .copy s = some (p,v))
    (ok : s.pc ∈ controls) :
    v.kept = s.kept ∧ v.left = s.left ∧ v.pc ∈ controls := by
  obtain ⟨pc,h,d,l,⟨xs,f⟩⟩ := s
  change pc ∈ controls at ok
  simp [controls] at ok
  rcases ok with rfl | rfl | rfl | rfl
  · cases xs with
    | nil =>
      simp only [step,getBit] at go
      cases go
      exact ⟨rfl,rfl,by simp [controls]⟩
    | cons x xs =>
      simp only [step,getBit] at go
      cases go
      exact ⟨rfl,rfl,by cases x <;> simp [controls]⟩
  · simp only [step] at go
    cases go
    exact ⟨rfl,rfl,by simp [controls]⟩
  · simp only [step] at go
    cases go
    exact ⟨rfl,rfl,by simp [controls]⟩
  · cases go

theorem turn_prefix (i : ℕ) (s : Frame) (ok : s.pc ∈ controls) :
    let v := after .copy i s
    v.kept = s.kept ∧ v.left = s.left ∧ v.pc ∈ controls := by
  induction i generalizing s with
  | zero => exact ⟨rfl,rfl,ok⟩
  | succ i ih =>
    cases e : step .copy s with
    | none =>
      simp only [after,e]
      exact ⟨rfl,rfl,ok⟩
    | some pair =>
      obtain ⟨p,u⟩ := pair
      obtain ⟨a,b,c⟩ := turn_step e ok
      obtain ⟨h,l,k⟩ := ih u c
      simp only [after,e]
      exact ⟨h.trans a,l.trans b,k⟩

theorem turn_room (x d : Head) (i : ℕ) :
    let v := after .copy i (entry x d)
    v.kept = idle ∧ v.left = idle ∧ v.pc ∈ controls ∧
      size v ≤ cells x+max (cells d) (d.live.length+x.live.length) := by
  obtain ⟨a,b,c⟩ := turn_prefix i (entry x d) (by simp [entry,controls])
  refine ⟨a,b,c,((turn_path x d).peak rfl i).trans ?_⟩
  have h : cells idle = 0 := rfl
  rw [size,exit]
  simp only [h,turn_max,(turn_eq x d).2.2.2.1,zero_add,add_zero]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.turn_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.run_turn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.transfer_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.turn_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.turn_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.turn_room
