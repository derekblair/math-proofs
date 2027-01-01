import URMDirectTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker Linker.Template Linker.Producer Dense
variable {b k : ℕ}

theorem built_ext {m : ℕ} {t : Tree b} {s : Archive} {data : List Bool}
    (x y : Built m t s data) (e : x.archive = y.archive) : x = y := by
  have rows : x.rows = y.rows := Subtype.ext (x.rows.property.trans y.rows.property.symm)
  cases x
  cases y
  cases rows
  cases e
  rfl

theorem close_eq {α : Type} {p : Codec α} {ys : List α} {start d : Archive}
    {prior data stack : List Bool} (a : Param b) (m : ℕ) (t : Tree b)
    (past : Adds start prior d) (prev : ℕ) (f : Bank → Layer b) (step : Bank → Bank)
    (same : ∀ z, (f z).1 = (step z,price a m t))
    (fits : Handles p (layer m t ys) step)
    (order : prior ++ ((series (payloadField b)).write (rawInput m t) ++
      (series p).write ys) = data)
    (bill : prev + nodeFee a m t = total (nodeFee a m) t)
    (trail : Trail b stack (delay m t) (rightDepth t)) :
    (close a m t past prev f step same fits order bill trail).toBuilt =
      complete m t past step fits order := by
  apply built_ext
  change (settle d (f fresh).1.1 []).2 = (settle d (step fresh) []).2
  rw [same fresh]

/-- Equality includes the cost field of the archive. Only the
reference proof invokes the earlier traversal. -/
theorem build_eq (a : Param b) (n m : ℕ) (o : Outline b k) (s : Archive) (c d : Clock b) (stack : List Bool) :
    (build a n m o s c d stack).toBuilt = visit n m o s := by
  induction o generalizing s c d stack with
  | leaf => rw [build,close_eq,visit]
  | add x o ih | drop x o ih =>
    rw [build,close_eq,visit]
    apply built_ext
    simp only [complete,ih]
  | edge x y e o ih =>
    rw [build,close_eq,visit]
    apply built_ext
    simp only [complete,ih]
  | join l r il ir =>
    rw [build,close_eq,visit]
    apply built_ext
    simp only [complete,ir,il]

theorem release_eq (a : Param b) (n m : ℕ) (o : Outline b k)
    (c d : Clock b) (tail : List Bool) :
    release (build a n m o ⟨[false],2⟩ c d []).archive tail = generate n m o tail := by
  change release (build a n m o ⟨[false],2⟩ c d []).toBuilt.archive tail = _
  rw [build_eq,generate]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.built_ext
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.close_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.build_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.release_eq
