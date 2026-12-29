import URMDirectEmitClose
import URMFramePileRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open Linker Linker.Template Linker.Producer Dense
variable {b k : ℕ}

/-- The group's five turns deliver the raw pile. For any free
side left by the last turn, the grouped reader consumes exactly
the returned bits. Its final side is the one passed to the next
close. No second read is charged. -/
def closing (b : ℕ) (a : Archive) (z : Bank) : Route := fun f g high =>
  nested a z f g high ∧ Sequential.Serial.Memory.Frame.Plain.Drains b (settle a z []).1

theorem closing_paid {α : Type} {p : Codec α} {ys : List α} (d : Archive)
    (m : ℕ) (t : Tree b) (f : Bank → Bank)
    (fits : Handles p (layer m t ys) f) (writes : Writes f) :
    Paid d (settle d (f fresh) []).2 (closing b d (f fresh)) := by
  have paid := nested_paid (p := p) (xs := rawStates m t) (ys := ys) (step := f) fits d writes
  have pile := (finish_spec (p := p) (xs := rawStates m t) (ys := ys) (f := f) fits d []).1
  refine ⟨paid.1,?_⟩
  intro seed free ok
  obtain ⟨g,high,path,exit,room⟩ := paid.2 seed free ok
  refine ⟨g,high,⟨path,?_⟩,exit,room⟩
  rw [pile]
  apply Sequential.Serial.Memory.Frame.Plain.drains_pile (KeyBits.Canon.rawRows (base m : Word m) t)
  rw [KeyBits.Canon.incoming_labels]
  exact incoming_good (base m : Word m) t

/-- The operator takes its banks and incoming archives from visit.
Only the seven free sides and the maximum are additional observations. -/
def route (n m : ℕ) : Outline b k → Archive → Route
  | .leaf, a =>
    let z := emitFixed ((k+1)+(k+1)) n (m := m) (⟨0,0,initial b⟩,0,1) fresh
    followed (header false false a) (closing b (arity false false a) z)
  | .add x c, a =>
    let d := arity true false a
    let p := visit n m c d
    let z := single p.rows (rows_good m (openTree c))
      (emitAdd ((k+1)+(k+1)) n m x) fresh
    followed (followed (header true false a) (route n m c d)) (closing b p.archive z)
  | .drop x c, a =>
    let d := arity true false a
    let p := visit n m c d
    let z := single p.rows (rows_good m (openTree c))
      (emitForget ((k+1)+(k+1)) n m x) fresh
    followed (followed (header true false a) (route n m c d)) (closing b p.archive z)
  | .edge x y e c, a =>
    let d := arity true false a
    let p := visit n m c d
    let z := single p.rows (rows_good m (openTree c))
      (decideEdge n m (orient k e.1 e.2).value x y) fresh
    followed (followed (header true false a) (route n m c d)) (closing b p.archive z)
  | .join l r, a =>
    let d := arity true true a
    let p := visit n m l d
    let q := visit n m r p.archive
    let z := cross p.rows q.rows (rows_good m (openTree l)) (rows_good m (openTree r))
      (emitJoin ((k+1)+(k+1)) n m) fresh
    let left := followed (header true true a) (route n m l d)
    followed (followed left (route n m r p.archive)) (closing b q.archive z)

theorem finish_paid {α : Type} {p : Codec α} {ys : List α} {a d : Archive}
    {prior data : List Bool} (m : ℕ) (t : Tree b)
    (past : Adds a prior d) (f : Bank → Bank)
    (fits : Handles p (layer m t ys) f)
    (order : prior ++ ((series (payloadField b)).write (rawInput m t) ++
      (series p).write ys) = data)
    (r : Route) (writes : Writes f) (ok : Paid a d r) :
    Paid a (complete m t past f fits order).archive (followed r (closing b d (f fresh))) :=
  followed_paid ok (closing_paid d m t f fits writes)

theorem route_paid (n m : ℕ) (o : Outline b k) (a : Archive) :
    Paid a (visit n m o a).archive (route n m o a) := by
  induction o generalizing a with
  | leaf =>
    rw [visit,route]
    apply finish_paid
    · apply writes_leaf
    · exact header_paid false false a
  | add _ c ih | drop _ c ih | edge _ _ _ c ih =>
    rw [visit,route]
    apply finish_paid
    · first | apply writes_add | apply writes_drop | apply writes_edge
    · exact followed_paid (header_paid true false a) (ih _)
  | join l r il ir =>
    rw [visit,route]
    apply finish_paid
    · apply writes_join
    · exact followed_paid (followed_paid (header_paid true true a) (il _)) (ir _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.closing_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.finish_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.route_paid
