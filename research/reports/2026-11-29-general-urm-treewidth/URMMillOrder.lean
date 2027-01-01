import URMMillControl

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

/-- A load step spends three units of rank and can put two back
on the reversed word. Picking a digit opens one more paired pass. -/
def level (s : State) :=
  let k := 2*s.digits.live.length
  match s.phase with
  | .load => 3*s.src.live.length+k+4
  | .seed | .row .. | .back => k+3
  | .pick => k+2
  | .clear => 1
  | .halt => 0

def rest (s : State) : ℕ :=
  match s.phase with
  | .seed | .row .. => 2*s.base.live.length+s.saved.live.length+1
  | .back => s.saved.live.length
  | .clear => s.base.live.length
  | _ => 0

theorem move_lt {s u : State} {p : ℕ} (go : move s = some (p,u)) :
    level u < level s ∨ (level u = level s ∧ rest u < rest s) := by
  obtain ⟨q,⟨ys,f⟩,⟨bs,g⟩,⟨xs,i⟩,z,⟨us,j⟩,v⟩ := s
  cases q with
  | halt => cases go
  | load =>
    cases ys <;> simp only [move,getBit] at go <;> cases go <;>
      left <;> simp only [level,putBit,List.length_nil,List.length_cons] <;> omega
  | pick =>
    cases bs <;> simp only [move,getBit] at go <;> cases go <;>
      left <;> simp only [level,List.length_nil,List.length_cons] <;> omega
  | seed | row =>
    cases xs <;> simp only [move,getBit] at go <;> cases go <;>
      right <;> refine ⟨rfl,?_⟩ <;>
      simp only [rest,putBit,List.length_nil,List.length_cons] <;> omega
  | back =>
    cases us with
    | nil =>
      simp only [move,getBit] at go
      cases go
      left
      simp only [level]
      omega
    | cons =>
      simp only [move,getBit] at go
      cases go
      exact Or.inr ⟨rfl,Nat.lt_succ_self _⟩
  | clear =>
    cases xs with
    | nil =>
      simp only [move,getBit] at go
      cases go
      exact Or.inl (show 0 < 1 by decide)
    | cons =>
      simp only [move,getBit] at go
      cases go
      exact Or.inr ⟨rfl,Nat.lt_succ_self _⟩

/-- The two numerical parameters are observations only. -/
def run (s : State) (j w : ℕ) : State × ℕ × ℕ :=
  match go : move s with
  | none => (s,j,w)
  | some (p,u) => run u (j+1) (w+p)
termination_by (level s,rest s)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (level u,rest u) (level s,rest s)
  rcases move_lt go with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem Path.run_eq {s u : State} {j w : ℕ} (tr : Path s j w u) (stop : move u = none)
    (k p : ℕ) : run s k p = (u,k+j,p+w) := by
  revert k p
  revert stop
  induction tr with
  | nil =>
    intro stop k p
    rw [run]
    simp only [stop,add_zero]
  | cons go _ ih =>
    intro stop k p
    rw [run]
    simp only [go]
    rw [ih stop]
    simp only [add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.move_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Path.run_eq
