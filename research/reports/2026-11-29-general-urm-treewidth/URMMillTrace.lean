import URMMillAtom
import URMMillRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

theorem dispatch_step {s t : State} {p : ℕ} (go : move s = some (p,t)) :
    tick (.dispatch s) = some (1,enter s (code s.phase)) := by
  obtain ⟨q,y,b,x,z,u,v⟩ := s
  cases q <;> first | rfl | cases go

theorem Path.atoms {s t : State} {j w : ℕ} (tr : Path s j w t) :
    Atoms (.dispatch s) (w+j) (.dispatch t) := by
  induction tr with
  | nil => exact Atoms.nil _
  | @cons s u v p j w go _ ih =>
    have a := execute_atoms (code s.phase) s
    rw [execute_move go] at a
    rw [show p+w+(1+j) = 1+(p+(w+j)) by omega]
    exact Atoms.cons (dispatch_step go) (a.join ih)

theorem positive {x y : Node} {p : ℕ} (go : tick x = some (p,y)) : 1 ≤ p := by
  cases x with
  | dispatch s =>
    cases h : s.phase <;> simp only [tick,h] at go <;> cases go <;> decide
  | gate | push => simp only [tick] at go; cases go; decide
  | pop s i k =>
    cases h : getBit (readHead s i) with
    | none => simp only [tick,h] at go; cases go; decide
    | some pair =>
      obtain ⟨a,v⟩ := pair
      simp only [tick,h] at go
      cases go
      decide

def after : ℕ → Node → Node × ℕ
  | 0, x => (x,0)
  | j+1, x =>
    match tick x with
    | none => (x,0)
    | some (p,y) =>
      let z := after j y
      (z.1,p+z.2)

theorem Atoms.replay {x y : Node} {p : ℕ} (tr : Atoms x p y) :
    ∃ j ≤ p, after j x = (y,p) := by
  induction tr with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons go _ ih =>
    obtain ⟨j,b,h⟩ := ih
    have a := positive go
    exact ⟨j+1,by omega,by simp only [after,go,h]⟩

def cost (d r : ℕ) := price d r+steps d r

theorem cost_eq (d r : ℕ) : cost d r = 33*d*r+23*d+14*r+10 := by
  unfold cost price steps
  ring

theorem full_trace {d r : ℕ} (x : Bus d) (y : Bus r) (f : Words) :
    let s := start (List.ofFn x) (List.ofFn y) f
    let a := output (List.ofFn (multiply d x r y).value)
    ∃ g, run s 0 0 = (mount .halt a g,steps d r,price d r) ∧
      Atoms (.dispatch s) (cost d r) (.dispatch (mount .halt a g)) ∧
      ∃ j ≤ cost d r, after j (.dispatch s) = (.dispatch (mount .halt a g),cost d r) := by
  obtain ⟨g,tr,h⟩ := run_spec x y f
  exact ⟨g,h,tr.atoms,tr.atoms.replay⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.dispatch_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Path.atoms
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.positive
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Atoms.replay
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.cost_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.full_trace
