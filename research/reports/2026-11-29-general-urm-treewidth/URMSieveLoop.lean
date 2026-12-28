import URMSieveSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
open Forest.Stream.Returns (Head putBit getBit)

/-- In a stopped pair the next elementary action is a selector pop.
Only the carry is reset. All four heads persist between fields. -/
inductive State where
  | active (selector : Head) (enable : Bool) (x : Shuttle.Frame)
  | done (selector acc tape temp : Head)

def step : State → Option (ℕ × State)
  | .done .. => none
  | .active h a x =>
    match Shuttle.step (.joint true a) x with
    | some (p,y) => some (p,.active h a y)
    | none =>
      match getBit h with
      | none => some (1,.done h x.left x.right x.temp)
      | some (b,k) => some (3,.active k b {x with pc := .read false})

def wait (h : Head) (u : Reader) (a c : Bool) : State :=
  .active h a ⟨.done c,u.acc,u.tape,⟨[],u.spare⟩⟩

def finish (h : Head) (u : Reader) : State := .done h u.acc u.tape ⟨[],u.spare⟩

inductive Path : State → ℕ → ℕ → State → Prop where
  | nil (x) : Path x 0 0 x
  | cons {x y z : State} {i p q : ℕ} (go : step x = some (p,y)) (tail : Path y i q z) :
      Path x (1+i) (p+q) z

theorem Path.join {x y z : State} {i j p q : ℕ} (a : Path x i p y) (b : Path y j q z) :
    Path x (i+j) (p+q) z := by
  induction a with
  | nil => simpa only [zero_add] using b
  | cons go _ ih =>
    rw [add_assoc,add_assoc]
    exact Path.cons go (ih b)

theorem lift_pair {a : Bool} {x y : Shuttle.Frame} {i p : ℕ} (h : Head)
    (tr : Shuttle.Path (.joint true a) x i p y) :
    Path (.active h a x) i p (.active h a y) := by
  induction tr with
  | nil => exact Path.nil _
  | @cons x y z j q w go _ ih =>
    have link : step (.active h a x) = some (q,.active h a y) := by rw [step,go]
    exact Path.cons link ih

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.Path.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Sieve.Loop.lift_pair
