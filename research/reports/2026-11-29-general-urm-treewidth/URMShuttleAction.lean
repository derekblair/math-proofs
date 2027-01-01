import URMShuttleLogic

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
open Forest.Stream.Returns (Head putBit getBit)

inductive Point where
  | read (c : Bool)
  | selectOp (x c : Bool)
  | right (k : Option Bool → Logic)
  | applyGate (t : Logic)
  | deliver (c : Bool)
  | give (b c : Bool)
  | done (c : Bool)

structure Frame where
  pc : Point
  left : Head
  right : Head
  temp : Head

/-- The only unbounded data are three tapes. A successful left
pop pays for a dispatch on the latched mode, bit and carry.
Neither failed left tests nor the return loop dispatch. -/
def step (o : Mode) (s : Frame) : Option (ℕ × Frame) :=
  match s.pc with
  | .read c =>
    match getBit s.left with
    | none => some (1,{s with pc := .deliver c})
    | some (x,h) => some (3,{s with pc := .selectOp x c, left := h})
  | .selectOp x c => some (1,{s with pc := .right (root o x c)})
  | .right k =>
    match getBit s.right with
    | none => some (1,{s with pc := .applyGate (k none)})
    | some (y,h) => some (3,{s with pc := .applyGate (k (some y)), right := h})
  | .applyGate (.gate g a b k) =>
    some (1,{s with pc := .applyGate (k (Mill.bitOp g a b))})
  | .applyGate (.save b c) => some (2,{s with pc := .read c, temp := putBit b s.temp})
  | .deliver c =>
    match getBit s.temp with
    | none => some (1,{s with pc := .done c})
    | some (b,h) => some (3,{s with pc := .give b c, temp := h})
  | .give b c => some (2,{s with pc := .deliver c, left := putBit b s.left})
  | .done _ => none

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

theorem logic_path (o : Mode) (t : Logic) (l r h : Head) :
    Path o ⟨.applyGate t,l,r,h⟩ (length t+1) (length t+2)
      ⟨.read (eval t).2,l,r,putBit (eval t).1 h⟩ := by
  induction t with
  | save b c =>
    exact Path.cons (x:=⟨.applyGate (.save b c),l,r,h⟩) (p:=2)
      (y:=⟨.read c,l,r,putBit b h⟩) rfl (Path.nil _)
  | gate g a b k ih =>
    let v := k (Mill.bitOp g a b)
    have go : step o ⟨.applyGate (.gate g a b k),l,r,h⟩ =
        some (1,⟨.applyGate v,l,r,h⟩) := rfl
    change Path o _ (length v+1+1) (length v+1+2) _
    rw [show length v+1+1 = 1+(length v+1) by omega,
      show length v+1+2 = 1+(length v+2) by omega]
    exact Path.cons go (ih (Mill.bitOp g a b))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.Path.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.logic_path
