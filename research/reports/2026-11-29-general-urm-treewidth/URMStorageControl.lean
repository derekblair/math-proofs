import URMStorageFiles

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Finite control, two flag bits and nine head roles. A reading
state uses the field phase. In phase done, take chooses between
retaining and discarding the ordered word. No counter lives here. -/
inductive Node where
  | next (rows : Head) (lock : Bool) (s : Spindle.State) (stack : Head)
  | reading (rows : Head) (lock take : Bool) (s : Spindle.State) (stack : Head)
  | rewind (rows : Head) (lock : Bool) (s : Spindle.State) (stack : Head)
  | output (rows : Head) (lock : Bool) (s : Spindle.State) (stack dst : Head)
  | halt (rows : Head) (lock : Bool) (s : Spindle.State) (stack dst : Head)

/-- Stop tests are charged on the transition that changes
phase. Deciding what to do never inspects a list length. -/
def move : Node → Option (ℕ × Node)
  | .next r l s w =>
    match getBit r with
    | none => some (1,.rewind r l s w)
    | some (b,q) => some (6,.reading q (l || b) (b && !l) s w)
  | .reading r l take s w =>
    if s.phase = .done then
      match getBit s.ordered with
      | none => some (1,.next r l (Spindle.restart s s.ordered) w)
      | some (b,q) =>
        let t := {s with ordered := q}
        if take then some (5,.reading r l take t (putBit b w))
        else some (3,.reading r l take t w)
    else some (Spindle.charge s,.reading r l take (Spindle.step s) w)
  | .rewind r l s w =>
    match getBit s.saved with
    | none => some (1,.output r l s w ⟨[],[]⟩)
    | some (b,q) =>
      some (5,.rewind r l {s with saved := q,source := putBit b s.source} w)
  | .output r l s w dst =>
    match getBit w with
    | none => some (1,.halt r l s w dst)
    | some (b,q) => some (5,.output r l s q (putBit b dst))
  | .halt .. => none

/-- The two costs are external readings of a cumulative meter. -/
inductive Path : Node → ℕ → Node → ℕ → Prop where
  | stop (x p) : Path x p x p
  | tick {x y z : Node} {p q k : ℕ} (go : move x = some (k,y))
      (tail : Path y (p+k) z q) : Path x p z q

theorem Path.join {x y z : Node} {p q u : ℕ}
    (a : Path x p y q) (b : Path y q z u) : Path x p z u := by
  induction a with
  | stop => exact b
  | tick go _ ih => exact Path.tick go (ih b)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Path.join
