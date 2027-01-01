import URMMillCatalog

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

def command : Node → Code
  | .dispatch s => code s.phase
  | .pop _ i k => .pop i k
  | .push _ i b c => .push i b c
  | .gate _ g a b k => .gate g a b k

theorem enter_listed (s : State) {c : Code} (h : listed c) :
    listed (command (enter s c)) := by
  cases c with
  | exit p => exact root_listed p
  | pop | push | gate => exact h

theorem tick_listed {x y : Node} {p : ℕ} (go : tick x = some (p,y))
    (h : listed (command x)) : listed (command y) := by
  cases x with
  | dispatch s =>
    cases e : s.phase <;> simp only [tick,e] at go <;> cases go <;>
      exact enter_listed s (root_listed _)
  | push s i b c =>
    simp only [tick] at go
    cases go
    exact enter_listed _ (push_listed (i:=i) (b:=b) (c:=c) h)
  | gate s g a b k =>
    simp only [tick] at go
    cases go
    exact enter_listed s (gate_listed (g:=g) (a:=a) (b:=b) (k:=k) h)
  | pop s i k =>
    cases e : getBit (readHead s i) with
    | none =>
      simp only [tick,e] at go
      cases go
      exact enter_listed s (pop_listed (i:=i) (k:=k) h none)
    | some pair =>
      obtain ⟨a,t⟩ := pair
      simp only [tick,e] at go
      cases go
      exact enter_listed _ (pop_listed (i:=i) (k:=k) h (some a))

theorem after_listed (j : ℕ) (x : Node) (h : listed (command x)) :
    listed (command (after j x).1) := by
  induction j generalizing x with
  | zero => exact h
  | succ j ih =>
    cases e : tick x with
    | none => simpa only [after,e] using h
    | some pair =>
      obtain ⟨p,y⟩ := pair
      simp only [after,e]
      exact ih y (tick_listed e h)

/-- One list suffices for every run, independent of all widths
and even the initial free cells. No instruction lookup is required. -/
theorem finite_control (s : State) (j : ℕ) :
    command (after j (.dispatch s)).1 ∈ catalog := by
  have h := after_listed j (.dispatch s) (root_listed s.phase)
  apply h
  generalize command (after j (.dispatch s)).1 = c
  cases c <;> rw [fragments] <;> exact List.mem_cons.mpr (.inl rfl)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.enter_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.tick_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.after_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.finite_control
