import URMDirectFineResult

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
variable {α : Type}

def running : State α → Bool
  | .done .. | .invalid => false
  | _ => true

/-- The proof gives nine credits per remaining input bit, one
per pending stack cell, and a phase offset for the two endpoint
shuttles. No credit counter is part of the control state. -/
def measure : State α → ℕ
  | .down x s _ _ | .scan _ x s _ _ => 9*x.length + s.length + 1
  | .up x s _ _ | .pop _ x s _ _ _ => 9*x.length + s.length + 2
  | .word true x s _ _ _ => 9*x.length + s.length + 6
  | .word false x s _ _ _ => 9*x.length + s.length + 5
  | .done .. | .invalid => 0

theorem progress (f : Ports α) (v : State α) (go : running v = true) :
    measure (move f v).2 < measure v := by
  cases v with
  | invalid | done => simp [running] at go
  | down xs s c z =>
    match xs with
    | [] | [false] | [true] | [true,false] | false::false::_ | false::true::_ |
      true::false::_::_ | true::true::_ =>
      simp [move,measure] <;> omega
  | up xs s c z =>
    match s with
    | [] | [false] | [true] | [true,true] | [true,true,true] | false::false::_ |
      false::true::_ | true::false::_ | true::true::false::_ | true::true::true::_::_ =>
      simp [move,measure] <;> omega
  | scan h xs s c z =>
    match xs with
    | [] | false::_ | true::_ =>
      cases h <;> simp [move,measure,nextTag] <;> omega
  | word a xs s c d z =>
    cases c <;> cases xs <;> cases a <;> simp [move,measure] <;> omega
  | pop h xs s c d z =>
    match s with
    | [] | [true] | false::_ | true::_::_ =>
      cases h <;> simp [move,measure,issue] <;> omega

/-- The local meter is an accumulator. Stop as soon as a terminal
control point is reached. This also terminates on malformed input. -/
def execute (f : Ports α) (v : State α) (p : ℕ) : State α × ℕ :=
  if go : running v = true then
    let z := move f v
    execute f z.2 (p+z.1)
  else (v,p)
termination_by measure v
decreasing_by exact progress f v go

theorem execute_pause (f : Ports α) (i : ℕ) (v : State α) (p : ℕ)
    (xs s c : List Bool) (z : α) (q : ℕ)
    (eq : pause f i v = (.done xs s c z,q)) :
    execute f v p = (.done xs s c z,p+q) := by
  induction i generalizing v p q with
  | zero =>
    simp only [pause,Prod.mk.injEq] at eq
    rw [eq.1,eq.2,execute,dif_neg (by simp [running]),add_zero]
  | succ i ih =>
    by_cases go : running v = true
    · let r := move f v
      let y := pause f i r.2
      change (y.1,r.1+y.2) = _ at eq
      have a := (Prod.mk.inj eq).1
      have b := (Prod.mk.inj eq).2
      have tail : pause f i r.2 = (.done xs s c z,y.2) := Prod.ext a rfl
      rw [execute,dif_pos go,← b,← add_assoc]
      exact ih r.2 (p+r.1) y.2 tail
    · cases v with
      | done =>
        rw [wait_done] at eq
        simp only [Prod.mk.injEq] at eq
        rw [execute,dif_neg go,eq.1,eq.2,add_zero]
      | invalid =>
        have bad (k : ℕ) : (pause f k .invalid).1 = .invalid := by
          induction k with
          | zero => rfl
          | succ k h => exact h
        have contra := bad (i+1)
        rw [eq] at contra
        cases contra
      | _ => simp [running] at go

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.progress
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.Fine.execute_pause
