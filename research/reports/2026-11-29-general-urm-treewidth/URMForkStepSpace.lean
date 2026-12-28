import URMForkStepCapacity

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
open Forest.Stream.Returns (Head putBit getBit)

def size (s : Frame) := cells s.kept+cells s.made+cells s.left+cells s.right

def after (o : Mode) : ℕ → Frame → Frame
  | 0, s => s
  | j+1, s =>
    match step o s with
    | none => s
    | some (_,v) => after o j v

theorem grows {o : Mode} {s v : Frame} {p : ℕ} (go : step o s = some (p,v)) :
    size s ≤ size v := by
  obtain ⟨pc,⟨xs,f⟩,d,⟨l,g⟩,⟨r,h⟩⟩ := s
  cases pc with
  | done => cases go
  | read =>
    cases xs <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [size,cells,List.length_cons] <;> omega
  | restore =>
    cases l <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [size,cells,List.length_cons] <;> omega
  | collect =>
    cases r <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [size,cells,List.length_cons] <;> omega
  | mirror | inspect | gate | record | returnBit | give =>
    simp only [step] at go
    cases go
    simp only [size,cells,putBit,List.length_cons,List.length_tail] <;> omega

theorem Path.peak {o : Mode} {s v : Frame} {j p : ℕ} (tr : Path o s j p v)
    (halt : step o v = none) (i : ℕ) : size (after o i s) ≤ size v := by
  revert i
  revert halt
  induction tr with
  | nil =>
    intro halt i
    cases i <;> simp only [after,halt,le_refl]
  | cons go _ ih =>
    intro halt i
    cases i with
    | zero => exact (grows go).trans (ih halt 0)
    | succ i => simp only [after,go]; exact ih halt i

theorem Path.end_eq {o : Mode} {s v : Frame} {j p : ℕ} (tr : Path o s j p v) :
    after o j s = v := by
  induction tr with
  | nil => rfl
  | cons go _ ih =>
    rw [add_comm 1]
    simp only [after,go]
    exact ih

def capacity (s : Head) (g l r : List Bool) :=
  cells s+max g.length s.live.length+max l.length s.live.length+max r.length s.live.length

theorem final_size (f : Bool → Bool → Bool) (s : Head) (g l r : List Bool) :
    size (finish (forkHeads f s g l r)) = capacity s g l r := by
  obtain ⟨a,b,c,d⟩ := fork_max f s g l r
  simp only [size,finish,a,b,c,d,capacity]

/-- The maximum over all elementary prefixes is attained at
the final stop, even for a source of length zero. -/
theorem room (o : Mode) (s : Head) (g l r : List Bool) :
    (∀ i, size (after o i (start s g l r)) ≤ capacity s g l r) ∧
      size (after o ((8+gates o)*s.live.length+3) (start s g l r)) = capacity s g l r := by
  have tr := fork_path o s g l r
  have eq := final_size (emit o) s g l r
  exact ⟨fun i => ((tr.peak rfl i).trans eq.le), (congrArg size tr.end_eq).trans eq⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.grows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Path.peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Path.end_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.final_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.room
