import URMDecisionInterpret

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
open Forest.Stream.Returns (Head putBit getBit)

/-- The list is a mathematical record. No event is stored on
a head and no transition depends on the record. -/
inductive Event where
  | opening (work : ℕ)
  | exclusion (work : ℕ)

def Event.price : Event → ℕ
  | .opening p | .exclusion p => p

def openingWork (u : Sizes) (t b : List Bool) :=
  let x := Extent.recover u.exponent u.recoverEdges t
  Mill.onPlay ⟨u.cell,u.edges,u.socket,x.steps⟩ x.code b

def roundWork (v : Station) := (detail v.ctx v.marker v.force v.permit).2

variable {m : ℕ}

def localEvents : Machine m → List Event
  | .check bs t input force _ _ _ _ =>
    let u := walkScreen bs input force
    if u.check.bad then [] else [.opening (openingWork u.info t u.check.bank)]
  | .walk _ _ h v =>
    match getBit h with
    | none => []
    | some _ => [.exclusion (roundWork v)]
  | _ => []

def events (x : Machine m) : List Event :=
  match go : step x with
  | none => []
  | some (_,y) => localEvents x ++ events y
termination_by (level x,leftToRead x)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (level y,leftToRead y) (level x,leftToRead x)
  rcases step_lt go with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem events_step {x y : Machine m} {p : ℕ} (go : step x = some (p,y)) :
    events x = localEvents x ++ events y := by
  rw [events]
  simp only [go]

theorem events_halt (z : Account) : events (Machine.halt (m:=m) z) = [] := by
  rw [events]
  simp only [step]

def sumWork (xs : List Event) := (xs.map Event.price).sum

/-- Weighted trace of the same outer machine. Each opening and
probe is charged on its own transition, with no external bank list. -/
inductive Charged : Machine m → ℕ → ℕ → Account → Prop where
  | done (z : Account) : Charged (.halt z) 0 0 z
  | tick {x y : Machine m} {p j q : ℕ} {z : Account}
      (go : step x = some (p,y)) (tail : Charged y j q z) :
      Charged x (j+1) (p+sumWork (localEvents x)+q) z

theorem charged {x : Machine m} {j p : ℕ} {z : Account} (tr : Trace x j p z) :
    Charged x j (p+sumWork (events x)) z := by
  induction tr with
  | done z =>
    rw [events_halt]
    exact Charged.done z
  | @tick x y a j q z go _ ih =>
    have add (l r : List Event) : sumWork (l ++ r) = sumWork l+sumWork r := by
      simp only [sumWork,List.map_append,List.sum_append]
    rw [events_step go,add,show a+q+(sumWork (localEvents x)+sumWork (events y)) =
      a+sumWork (localEvents x)+(q+sumWork (events y)) by omega]
    exact Charged.tick go ih

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.events_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.events_halt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.charged
