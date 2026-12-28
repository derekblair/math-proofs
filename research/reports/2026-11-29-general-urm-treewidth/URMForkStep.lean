import URMSpindleFork

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
open Forest.Stream.Returns (Head putBit getBit)

/-- Constants and projections use only the stop test and the
latched input. The mask needs a separate binary gate. -/
inductive Mode where
  | copy
  | one
  | zero
  | last
  | mask (a : Bool)

def emit : Mode → Bool → Bool → Bool
  | .copy, _, x => x
  | .one, _, _ => true
  | .zero, _, _ => false
  | .last, e, _ => e
  | .mask a, _, x => a && x

def gates : Mode → ℕ
  | .mask _ => 1
  | _ => 0

inductive Point where
  | read
  | mirror (x : Bool)
  | inspect (x : Bool)
  | gate (a x : Bool)
  | record (y : Bool)
  | restore
  | returnBit (x : Bool)
  | collect
  | give (y : Bool)
  | done

structure Frame where
  pc : Point
  kept : Head
  made : Head
  left : Head
  right : Head

def dispatch (e x : Bool) : Mode → Point
  | .mask a => .gate a x
  | o => .record (emit o e x)

/-- Each test, gate, pop or push is one action. Even the
projections pay the one unit for inspecting the source end. -/
def step (o : Mode) (s : Frame) : Option (ℕ × Frame) :=
  match s.pc with
  | .read =>
    match getBit s.kept with
    | none => some (1,{s with pc := .restore})
    | some (x,h) => some (3,{s with pc := .mirror x, kept := h})
  | .mirror x => some (2,{s with pc := .inspect x, left := putBit x s.left})
  | .inspect x => some (1,{s with pc := dispatch s.kept.live.isEmpty x o})
  | .gate a x => some (1,{s with pc := .record (a && x)})
  | .record y => some (2,{s with pc := .read, right := putBit y s.right})
  | .restore =>
    match getBit s.left with
    | none => some (1,{s with pc := .collect})
    | some (x,h) => some (3,{s with pc := .returnBit x, left := h})
  | .returnBit x => some (2,{s with pc := .restore, kept := putBit x s.kept})
  | .collect =>
    match getBit s.right with
    | none => some (1,{s with pc := .done})
    | some (y,h) => some (3,{s with pc := .give y, right := h})
  | .give y => some (2,{s with pc := .collect, made := putBit y s.made})
  | .done => none

def modes : List Mode := [.copy,.one,.zero,.last,.mask false,.mask true]

def points : List Point :=
  [.read,.mirror false,.mirror true,.inspect false,.inspect true,
   .gate false false,.gate false true,.gate true false,.gate true true,
   .record false,.record true,.restore,.returnBit false,.returnBit true,
   .collect,.give false,.give true,.done]

theorem finite_control :
    modes.length = 6 ∧ points.length = 18 ∧
      (∀ o : Mode, o ∈ modes) ∧ (∀ p : Point, p ∈ points) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro o
    cases o with
    | mask a => cases a <;> simp [modes]
    | copy | one | zero | last => simp [modes]
  · intro p
    cases p with
    | gate a x => cases a <;> cases x <;> simp [points]
    | mirror x | inspect x | record x | returnBit x | give x => cases x <;> simp [points]
    | read | restore | collect | done => simp [points]

inductive Path (o : Mode) : Frame → ℕ → ℕ → Frame → Prop where
  | nil (x) : Path o x 0 0 x
  | cons {x y z : Frame} {j p w : ℕ} (go : step o x = some (p,y))
      (tail : Path o y j w z) : Path o x (1+j) (p+w) z

theorem Path.join {o : Mode} {x y z : Frame} {i j p q : ℕ}
    (a : Path o x i p y) (b : Path o y j q z) : Path o x (i+j) (p+q) z := by
  induction a with
  | nil => simpa only [zero_add] using b
  | cons go _ ih =>
    rw [add_assoc,add_assoc]
    exact Path.cons go (ih b)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.finite_control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.ForkStep.Path.join
