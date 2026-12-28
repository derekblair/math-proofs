import URMForkStepTurn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
open Forest.Stream.Returns (Head putBit getBit)

structure Stage where
  first : Bool
  data : Frame

/-- The first failed pop switches the three physical roles. The
old input remains present, the scratch becomes the new input
and the waiting file becomes the destination. -/
def rotate (v : Frame) : Frame := ⟨.collect,v.right,v.kept,v.left,v.made⟩

def attach (a : Bool) (v : Frame) : Stage :=
  match v.pc with
  | .done => if a then ⟨false,rotate v⟩ else ⟨false,v⟩
  | _ => ⟨a,v⟩

def tick (s : Stage) : Option (ℕ × Stage) :=
  match step .copy s.data with
  | none => none
  | some (p,v) => some (p,attach s.first v)

theorem attach_live {s v : Frame} {p : ℕ} (a : Bool) (go : step .copy s = some (p,v)) :
    attach a s = ⟨a,s⟩ := by
  obtain ⟨pc,h,d,l,r⟩ := s
  cases pc <;> first | rfl | cases go

inductive Route : Stage → ℕ → ℕ → Stage → Prop where
  | nil (x) : Route x 0 0 x
  | cons {x y z : Stage} {j p w : ℕ} (go : tick x = some (p,y))
      (tail : Route y j w z) : Route x (1+j) (p+w) z

theorem Route.join {x y z : Stage} {i j p q : ℕ} (a : Route x i p y) (b : Route y j q z) :
    Route x (i+j) (p+q) z := by
  induction a with
  | nil => simpa only [zero_add] using b
  | cons go _ ih =>
    rw [add_assoc,add_assoc]
    exact Route.cons go (ih b)

theorem lift_turn {s v : Frame} {j p : ℕ} (a : Bool) (tr : Path .copy s j p v) :
    Route (attach a s) j p (attach a v) := by
  induction tr with
  | nil => exact Route.nil _
  | @cons x y z i q w go _ ih =>
    have e : tick (attach a x) = some (q,attach a y) := by
      rw [attach_live a go]
      simp only [tick,go]
    exact Route.cons e ih

def beginPair (x t d : Head) : Stage := ⟨true,⟨.collect,d,t,idle,x⟩⟩

def endPair (a b : Transfer) : Stage := ⟨false,⟨.done,a.src,b.dst,idle,b.src⟩⟩

/-- No well-formedness condition on the temporary tape is
needed for simulation. Old live bits, if any, also move. -/
theorem pair_path (x t d : Head) :
    let a := turn x t
    let b := turn a.dst d
    Route (beginPair x t d) (2*x.live.length+1+(2*a.dst.live.length+1))
      (a.work+b.work) (endPair a b) := by
  let a := turn x t
  exact (lift_turn true (collect_path .copy d t idle x)).join
    (lift_turn false (collect_path .copy a.src d idle a.dst))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.attach_live
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.Route.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.lift_turn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Turn.pair_path
