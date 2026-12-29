import URMDirectEmitClose

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry
open Linker Linker.Template Linker.Producer Dense
variable {b k : ℕ}

/-- The operator takes its banks and incoming archives from visit.
Only the seven free sides and the maximum are additional observations. -/
def route (n m : ℕ) : Outline b k → Archive → Route
  | .leaf, a =>
    let z := emitFixed ((k+1)+(k+1)) n (m := m) (⟨0,0,initial b⟩,0,1) fresh
    followed (header false false a) (nested (arity false false a) z)
  | .add x c, a =>
    let d := arity true false a
    let p := visit n m c d
    let z := single p.rows (rows_good m (openTree c))
      (emitAdd ((k+1)+(k+1)) n m x) fresh
    followed (followed (header true false a) (route n m c d)) (nested p.archive z)
  | .drop x c, a =>
    let d := arity true false a
    let p := visit n m c d
    let z := single p.rows (rows_good m (openTree c))
      (emitForget ((k+1)+(k+1)) n m x) fresh
    followed (followed (header true false a) (route n m c d)) (nested p.archive z)
  | .edge x y e c, a =>
    let d := arity true false a
    let p := visit n m c d
    let z := single p.rows (rows_good m (openTree c))
      (decideEdge n m (orient k e.1 e.2).value x y) fresh
    followed (followed (header true false a) (route n m c d)) (nested p.archive z)
  | .join l r, a =>
    let d := arity true true a
    let p := visit n m l d
    let q := visit n m r p.archive
    let z := cross p.rows q.rows (rows_good m (openTree l)) (rows_good m (openTree r))
      (emitJoin ((k+1)+(k+1)) n m) fresh
    let left := followed (header true true a) (route n m l d)
    followed (followed left (route n m r p.archive)) (nested q.archive z)

theorem finish_paid {α : Type} {p : Codec α} {ys : List α} {a d : Archive}
    {prior data : List Bool} (m : ℕ) (t : Tree b)
    (past : Adds a prior d) (f : Bank → Bank)
    (fits : Handles p (layer m t ys) f)
    (order : prior ++ ((series (payloadField b)).write (rawInput m t) ++
      (series p).write ys) = data)
    (r : Route) (writes : Writes f) (ok : Paid a d r) :
    Paid a (complete m t past f fits order).archive (followed r (nested d (f fresh))) :=
  followed_paid ok (nested_paid (p := p) (xs := rawStates m t) (ys := ys) (step := f) fits d writes)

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
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.finish_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Carry.route_paid
