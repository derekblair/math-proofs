import URMForkStepPath

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
open Forest.Stream.Returns (Head putBit getBit)

/-- Reserve a gate even for a projection and two actions per
pending return bit. Only the termination proof uses this rank. -/
def rank (s : Frame) : ℕ :=
  let t := 2*s.left.live.length+2*s.right.live.length
  let u := 9*s.kept.live.length+t+3
  match s.pc with
  | .read => u
  | .mirror _ => u+8
  | .inspect _ => u+5
  | .gate .. => u+4
  | .record _ => u+3
  | .restore => t+2
  | .returnBit _ => t+3
  | .collect => 2*s.right.live.length+1
  | .give _ => 2*s.right.live.length+2
  | .done => 0

theorem step_lt {o : Mode} {s v : Frame} {p : ℕ} (go : step o s = some (p,v)) :
    rank v < rank s := by
  obtain ⟨pc,⟨xs,f⟩,d,⟨l,g⟩,⟨r,h⟩⟩ := s
  cases pc with
  | done => cases go
  | read =>
    cases xs <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [rank,List.length_nil,List.length_cons] <;> omega
  | restore =>
    cases l <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [rank,List.length_nil,List.length_cons] <;> omega
  | collect =>
    cases r <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [rank,List.length_nil,List.length_cons] <;> omega
  | inspect =>
    simp only [step] at go
    cases go
    cases o <;> simp only [rank,dispatch] <;> omega
  | mirror | gate | record | returnBit | give =>
    simp only [step] at go
    cases go
    simp only [rank,putBit,List.length_cons] <;> omega

def run (o : Mode) (s : Frame) (j p : ℕ) : Frame × ℕ × ℕ :=
  match go : step o s with
  | none => (s,j,p)
  | some (q,v) => run o v (j+1) (p+q)
termination_by rank s
decreasing_by exact step_lt go

theorem Path.run_eq {o : Mode} {x y : Frame} {j p : ℕ}
    (tr : Path o x j p y) (stop : step o y = none) (i q : ℕ) :
    run o x i q = (y,i+j,q+p) := by
  revert i q
  revert stop
  induction tr with
  | nil =>
    intro stop i q
    rw [run]
    simp only [stop,add_zero]
  | cons go _ ih =>
    intro stop i q
    rw [run]
    simp only [go]
    rw [ih stop,add_assoc,add_assoc]

theorem run_fork (o : Mode) (s : Head) (g l r : List Bool) :
    let z := forkHeads (emit o) s g l r
    run o (start s g l r) 0 0 =
      (finish z,(8+gates o)*s.live.length+3,z.work+gates o*s.live.length) := by
  simpa only [zero_add] using (fork_path o s g l r).run_eq rfl 0 0

def execute (o : Mode) (s : Head) (g l r : List Bool) : Forked :=
  let (v,_,p) := run o (start s g l r) 0 0
  ⟨v.kept,v.made,v.left,v.right,p⟩

theorem execute_eq (o : Mode) (s : Head) (g l r : List Bool) :
    let z := forkHeads (emit o) s g l r
    execute o s g l r = {z with work := z.work+gates o*s.live.length} := by
  rw [execute,run_fork] <;> rfl

theorem execute_fee (o : Mode) (s : Head) (g l r : List Bool) :
    (execute o s g l r).work = (18+gates o)*s.live.length+3 := by
  obtain ⟨_,_,_,_,paid,_⟩ := forkHeads_spec (emit o) s g l r
  simp only [execute_eq,paid,forkFee,add_mul]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.step_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Path.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.run_fork
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.execute_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.execute_fee
