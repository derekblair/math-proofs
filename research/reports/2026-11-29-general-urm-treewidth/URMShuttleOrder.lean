import URMShuttlePath

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
open Forest.Stream.Returns (Head putBit getBit)

def height (k : Option Bool → Logic) :=
  max (length (k none)) (max (length (k (some false))) (length (k (some true))))

theorem root_height (o : Mode) (x c : Bool) : height (root o x c) = gates o := by
  simp only [height,root,column_length,max_self]

theorem branch_le (k : Option Bool → Logic) (v : Option Bool) : length (k v) ≤ height k := by
  unfold height
  cases v with
  | none => exact le_max_left _ _
  | some b => cases b <;> omega

/-- The bound for a pending right read takes the maximum over
all replies. It is needed only for termination, never for dispatch. -/
def rank (o : Mode) (s : Frame) : ℕ :=
  let u := (6+gates o)*s.left.live.length+2*s.temp.live.length
  match s.pc with
  | .read _ => u+2
  | .selectOp .. => u+gates o+7
  | .right k => u+height k+6
  | .applyGate t => u+length t+5
  | .deliver _ => 2*s.temp.live.length+1
  | .give .. => 2*s.temp.live.length+2
  | .done _ => 0

theorem step_lt {o : Mode} {s v : Frame} {p : ℕ} (go : step o s = some (p,v)) :
    rank o v < rank o s := by
  obtain ⟨pc,⟨l,f⟩,⟨r,g⟩,⟨t,h⟩⟩ := s
  cases pc with
  | done => cases go
  | read =>
    cases l <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [rank,List.length_cons,List.length_nil,mul_zero,Nat.mul_succ] <;> omega
  | selectOp | give =>
    simp only [step] at go
    cases go
    simp only [rank,root_height]
    omega
  | right k =>
    cases r with
    | nil =>
      have le := branch_le k none
      simp only [step,getBit] at go
      cases go
      simp only [rank]
      omega
    | cons b bs =>
      have le := branch_le k (some b)
      simp only [step,getBit] at go
      cases go
      simp only [rank]
      omega
  | applyGate a =>
    cases a <;> simp only [step] at go <;> cases go <;>
      simp only [rank,putBit,List.length_cons,length] <;> omega
  | deliver =>
    cases t <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [rank,List.length_cons,List.length_nil] <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.root_height
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.branch_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.step_lt
