import URMSieveLoopTrace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
open Forest.Stream.Returns (Head putBit getBit)

/-- All columns and selector tests use this one tail loop. -/
def run (x : State) (j p : ℕ) : State × ℕ × ℕ :=
  match go : step x with
  | none => (x,j,p)
  | some (a,y) => run y (j+1) (p+a)
termination_by (remaining x,inside x)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (remaining y,inside y) (remaining x,inside x)
  rcases step_lt go with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem Path.run_eq {x y : State} {j p : ℕ} (tr : Path x j p y)
    (stop : step y = none) (i q : ℕ) :
    run x i q = (y,i+j,q+p) := by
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

theorem run_scan (h : Head) (u : Reader) :
    let z := readFields h u
    run (wait h u false false) 0 u.work =
      (finish z.1 z.2,h.live.length*(13*u.acc.live.length+3)+1,z.2.work) := by
  obtain ⟨p,tr,paid⟩ := scan h u false false
  simpa only [zero_add,paid] using tr.run_eq rfl 0 u.work

def acc : State → Head
  | .active _ _ v => v.left
  | .done _ h _ _ => h

def read (h : Head) (u : Reader) : Head × ℕ :=
  let z := run (wait h u false false) 0 u.work
  (acc z.1,z.2.2)

theorem read_eq (h : Head) (u : Reader) :
    read h u = ((readFields h u).2.acc,(readFields h u).2.work) := by
  rw [read,run_scan] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.Path.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.run_scan
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.read_eq
