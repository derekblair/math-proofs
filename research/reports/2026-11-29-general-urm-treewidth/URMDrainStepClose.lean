import URMDrainStepRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
open Forest.Stream.Returns (Head getBit)

/-- A single discarded word uses the same stopped-shuttle
entry. The two other heads stay empty throughout. -/
def emptyHead (l : Head) : Head × ℕ :=
  let z := run (clearLeft false l ⟨[],[]⟩ ⟨[],[]⟩) 0 0
  match z.1 with
  | .halt _ h _ _ => (h,z.2.2)
  | _ => (l,z.2.2)

theorem emptyHead_eq (l : Head) : emptyHead l = Spindle.drain l := by
  rw [emptyHead,(drain_path false l ⟨[],[]⟩ ⟨[],[]⟩).run_eq rfl 0 0]
  simp only [zero_add,Prod.mk.eta]

theorem first_path (l r t : Head) :
    Path (.first l r t) (r.live.length+1) (Spindle.drain r).2
      (.second l (Spindle.drain r).1 t) := by
  obtain ⟨xs,f⟩ := r
  induction xs generalizing f with
  | nil =>
    have go : step (.first l ⟨[],f⟩ t) = some (1,.second l ⟨[],f⟩ t) := rfl
    exact Path.cons go (Path.nil _)
  | cons b xs ih =>
    have go : step (.first l ⟨b::xs,f⟩ t) = some (3,.first l ⟨xs,b::f⟩ t) := rfl
    simp only [List.length_cons]
    rw [show xs.length+1+1 = 1+(xs.length+1) by omega]
    exact Path.cons go (ih (b::f))

theorem second_path (l r t : Head) :
    Path (.second l r t) (t.live.length+1) (Spindle.drain t).2
      (clearLeft false l r (Spindle.drain t).1) := by
  obtain ⟨xs,f⟩ := t
  induction xs generalizing f with
  | nil =>
    have go : step (.second l r ⟨[],f⟩) = some (1,clearLeft false l r ⟨[],f⟩) := rfl
    exact Path.cons go (Path.nil _)
  | cons b xs ih =>
    have go : step (.second l r ⟨b::xs,f⟩) = some (3,.second l r ⟨xs,b::f⟩) := rfl
    simp only [List.length_cons]
    rw [show xs.length+1+1 = 1+(xs.length+1) by omega]
    exact Path.cons go (ih (b::f))

/-- Marker, permit and redundant output occupy the right,
temporary and left head respectively. All three empty tests
are included, even on entry with three empty stacks. -/
theorem close_path (l r t : Head) :
    Path (.first l r t) (r.live.length+1+(t.live.length+1)+(l.live.length+1))
      ((Spindle.drain r).2+(Spindle.drain t).2+(Spindle.drain l).2)
      (.halt false (Spindle.drain l).1 (Spindle.drain r).1 (Spindle.drain t).1) :=
  ((first_path l r t).join (second_path l (Spindle.drain r).1 t)).join
    (drain_path false l (Spindle.drain r).1 (Spindle.drain t).1)

theorem run_close (l r t : Head) :
    let n := l.live.length+r.live.length+t.live.length
    run (.first l r t) 0 0 =
      (.halt false (Spindle.drain l).1 (Spindle.drain r).1 (Spindle.drain t).1,n+3,3*n+3) := by
  intro n
  rw [(close_path l r t).run_eq rfl 0 0,(Spindle.drain_eq l).2.1,
    (Spindle.drain_eq r).2.1,(Spindle.drain_eq t).2.1]
  have a : 0+(r.live.length+1+(t.live.length+1)+(l.live.length+1)) = n+3 := by
    unfold n
    omega
  have b : 0+(3*r.live.length+1+(3*t.live.length+1)+(3*l.live.length+1)) = 3*n+3 := by
    unfold n
    omega
  rw [a,b]

def marker : State → List Bool
  | .halt _ _ r _ => r.live
  | _ => []

def cleanup (s d unused : List Bool) : List Bool × ℕ :=
  let z := run (.first ⟨unused,[]⟩ ⟨s,[]⟩ ⟨d,[]⟩) 0 0
  (marker z.1,z.2.2)

theorem cleanup_eq (s d unused : List Bool) :
    cleanup s d unused =
      ((Spindle.drain ⟨s,[]⟩).1.live,
        (Spindle.drain ⟨s,[]⟩).2+(Spindle.drain ⟨d,[]⟩).2+(Spindle.drain ⟨unused,[]⟩).2) := by
  rw [cleanup,(close_path ⟨unused,[]⟩ ⟨s,[]⟩ ⟨d,[]⟩).run_eq rfl 0 0]
  simp only [marker,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.emptyHead_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.first_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.second_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.close_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.run_close
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.cleanup_eq
