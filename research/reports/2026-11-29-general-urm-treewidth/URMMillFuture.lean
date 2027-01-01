import URMMillBounds

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

/-- Termination measure only. The state of the next dispatch is
unchanged by reducing a command in the middle of the script. -/
def future : Node → State × ℕ
  | .dispatch s => (s,0)
  | .pop s i k => execute (.pop i k) s
  | .push s i b c => execute (.push i b c) s
  | .gate s g a b k => execute (.gate g a b k) s

theorem enter_future (s : State) (c : Code) : future (enter s c) = execute c s := by
  cases c <;> rfl

theorem blocked {s : State} (h : move s = none) : tick (.dispatch s) = none := by
  obtain ⟨q,y,b,x,z,u,v⟩ := s
  cases q with
  | halt => rfl
  | load | seed | back | pick | row | clear =>
    simp only [move] at h
    split at h <;> cases h

def drops (x y : Node) :=
  level (future y).1 < level (future x).1 ∨
    (level (future y).1 = level (future x).1 ∧
      (rest (future y).1 < rest (future x).1 ∨
        (rest (future y).1 = rest (future x).1 ∧ (future y).2 < (future x).2)))

theorem dispatch_drops {s : State} {y : Node} {p : ℕ} (go : tick (.dispatch s) = some (p,y)) :
    drops (.dispatch s) y := by
  cases h : move s with
  | none => rw [blocked h] at go; cases go
  | some pair =>
    obtain ⟨k,t⟩ := pair
    rw [dispatch_step h] at go
    cases go
    unfold drops
    rw [enter_future,execute_move h]
    rcases move_lt h with lt | ⟨eq,lt⟩
    · exact Or.inl lt
    · exact Or.inr ⟨eq,Or.inl lt⟩

theorem inside_drops {x y : Node} {p : ℕ} (step : future x = bill p (future y))
    (pos : 1 ≤ p) : drops x y := by
  unfold drops
  rw [step]
  exact Or.inr ⟨rfl,Or.inr ⟨rfl,by simp only [bill]; omega⟩⟩

theorem tick_drops {x y : Node} {p : ℕ} (go : tick x = some (p,y)) : drops x y := by
  have pos := positive go
  cases x with
  | dispatch => exact dispatch_drops go
  | push | gate =>
    simp only [tick] at go
    cases go
    refine inside_drops ?_ pos
    rw [enter_future] <;> rfl
  | pop s i k =>
    cases h : getBit (readHead s i) with
    | none =>
      simp only [tick,h] at go
      cases go
      refine inside_drops ?_ pos
      rw [enter_future,future,execute,h]
    | some pair =>
      obtain ⟨a,t⟩ := pair
      simp only [tick,h] at go
      cases go
      refine inside_drops ?_ pos
      rw [enter_future,future,execute,h]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.enter_future
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.blocked
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.dispatch_drops
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.inside_drops
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.tick_drops
