import URMMillFuture

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

def current : Node → State
  | .dispatch s | .pop s .. | .push s .. | .gate s .. => s

/-- Run one elementary action at a time. The dispatch predictions
and ranks occur only in the proof of termination. -/
def runAtoms (x : Node) (w : ℕ) : State × ℕ :=
  match go : tick x with
  | none => (current x,w)
  | some (p,y) => runAtoms y (w+p)
termination_by (level (future x).1,rest (future x).1,(future x).2)
decreasing_by
  change Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
    (level (future y).1,rest (future y).1,(future y).2)
    (level (future x).1,rest (future x).1,(future x).2)
  rcases tick_drops go with lt | ⟨eq,lt | ⟨same,lt⟩⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    apply Prod.Lex.left
    exact lt
  · rw [eq,same]
    apply Prod.Lex.right
    apply Prod.Lex.right
    exact lt

theorem Atoms.runAtoms_eq {x y : Node} {p : ℕ} (tr : Atoms x p y) (stop : tick y = none)
    (w : ℕ) : runAtoms x w = (current y,w+p) := by
  revert w
  revert stop
  induction tr with
  | nil =>
    intro stop w
    rw [runAtoms]
    simp only [stop,add_zero]
  | cons go _ ih =>
    intro stop w
    rw [runAtoms]
    simp only [go]
    rw [ih stop,add_assoc]

theorem runAtoms_product {d r : ℕ} (x : Bus d) (y : Bus r) (f : Words) :
    let s := start (List.ofFn x) (List.ofFn y) f
    let a := output (List.ofFn (multiply d x r y).value)
    ∃ g, runAtoms (.dispatch s) 0 = (mount .halt a g,cost d r) ∧
      run s 0 0 = (mount .halt a g,steps d r,price d r) := by
  obtain ⟨g,h,tr,_⟩ := full_trace x y f
  exact ⟨g,by simpa only [current,zero_add] using tr.runAtoms_eq rfl 0,h⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Atoms.runAtoms_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.runAtoms_product
