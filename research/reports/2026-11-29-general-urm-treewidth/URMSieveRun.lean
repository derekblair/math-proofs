import URMSieveTick

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

variable {m : ℕ}

theorem tick_lt {x y : Machine m} {p : ℕ} (go : tick x = some (p,y)) :
    level y < level x ∨ (level y = level x ∧ leftToRead y < leftToRead x) := by
  rw [tick_eq] at go
  cases h : step x with
  | none => rw [h] at go; cases go
  | some pair =>
    obtain ⟨q,u⟩ := pair
    rw [h,Option.map_some] at go
    cases go
    exact step_lt h

/-- The same state transitions as the original interpreter. The
arithmetic counter is accumulated without constructing an event list. -/
def run (x : Machine m) (j p : ℕ) : Machine m × ℕ × ℕ :=
  match go : tick x with
  | none => (x,j,p)
  | some (a,y) => run y (j+1) (p+a)
termination_by (level x,leftToRead x)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (level y,leftToRead y) (level x,leftToRead x)
  rcases tick_lt go with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem run_trace {x : Machine m} {j p : ℕ} {z : Account} (tr : Charged x j p z)
    (startJ startP : ℕ) :
    run x startJ startP = (.halt z,startJ+j,startP+p) := by
  induction tr generalizing startJ startP with
  | done =>
    rw [run]
    simp only [tick,step,add_zero]
  | @tick x y a j q z go _ ih =>
    have next : tick x = some (a+sumWork (localEvents x),y) := by
      rw [tick_eq,go] <;> rfl
    rw [run]
    simp only [next]
    rw [ih,show startJ+1+j = startJ+(j+1) by omega,add_assoc startP]

theorem exact_run {x : Machine m} {j p : ℕ} {z : Account} (tr : Charged x j p z) :
    run x 0 0 = (.halt z,j,p) := by
  simpa only [zero_add] using run_trace tr 0 0

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.tick_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.run_trace
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.exact_run
