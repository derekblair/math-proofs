import URMShuttleRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
open Forest.Stream.Returns (Head getBit)

/-- The optional first two passes discard the right and temporary
words. Comparisons enter at active, with scratch initially empty.
A stopped shuttle is the control point for popping the left head.
No transition copies a live list or a free list. -/
inductive State where
  | first (l r t : Head)
  | second (l r t : Head)
  | active (x : Shuttle.Frame)
  | halt (carry : Bool) (l r t : Head)

def clearLeft (c : Bool) (l r t : Head) : State := .active ⟨.done c,l,r,t⟩

def step : State → Option (ℕ × State)
  | .first l r t =>
    match getBit r with
    | none => some (1,.second l r t)
    | some (_,q) => some (3,.first l q t)
  | .second l r t =>
    match getBit t with
    | none => some (1,clearLeft false l r t)
    | some (_,q) => some (3,.second l r q)
  | .active x =>
    match Shuttle.step .subtract x with
    | some (p,y) => some (p,.active y)
    | none =>
      let c := Shuttle.carry x.pc
      match getBit x.left with
      | none => some (1,.halt c x.left x.right x.temp)
      | some (_,q) => some (3,clearLeft c q x.right x.temp)
  | .halt .. => none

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

theorem lift_pair {x y : Shuttle.Frame} {i p : ℕ} (tr : Shuttle.Path .subtract x i p y) :
    Path (.active x) i p (.active y) := by
  induction tr with
  | nil => exact Path.nil _
  | @cons x y z j q w go _ ih =>
    have link : step (.active x) = some (q,.active y) := by rw [step,go]
    exact Path.cons link ih

/-- The last failed pop is charged. The other two heads and
the latched carry survive, even for an empty left word. -/
theorem drain_path (c : Bool) (l r t : Head) :
    Path (clearLeft c l r t) (l.live.length+1) (Spindle.drain l).2
      (.halt c (Spindle.drain l).1 r t) := by
  obtain ⟨xs,f⟩ := l
  induction xs generalizing f with
  | nil =>
    have go : step (clearLeft c ⟨[],f⟩ r t) = some (1,.halt c ⟨[],f⟩ r t) := rfl
    exact Path.cons go (Path.nil _)
  | cons b xs ih =>
    have go : step (clearLeft c ⟨b::xs,f⟩ r t) =
        some (3,clearLeft c ⟨xs,b::f⟩ r t) := rfl
    simp only [List.length_cons]
    rw [show xs.length+1+1 = 1+(xs.length+1) by omega]
    exact Path.cons go (ih (b::f))

def start (l r : Head) (k : List Bool) : State := .active (Shuttle.start l r k true)

theorem compare_path (l r : Head) (k : List Bool) :
    let v := pairHeads .subtract l r k true
    let z := Spindle.drain v.left
    Path (start l r k) (12*l.live.length+2+(v.left.live.length+1))
      (v.work+z.2) (.halt v.carry z.1 v.right v.temp) := by
  let v := pairHeads .subtract l r k true
  exact (lift_pair (Shuttle.pair_path .subtract l r k true)).join
    (drain_path v.carry v.left v.right v.temp)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.Path.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.lift_pair
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.drain_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.compare_path
