import URMDirectSettlement
import URMDirectTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker Linker.Template Linker.Producer Dense
variable {b k : ℕ}

/-- Observe the actual bank at each close of the direct traversal.
At a join the left archive and the parked tape start the right call.
This observer is separate from the producer's execution and meter. -/
def settleTree (a : Param b) (n m : ℕ) : Outline b k → Archive →
    Clock b → Clock b → List Bool → ℕ → ℕ
  | .leaf, s, _, _, _, high =>
    let step := emitFixed ((k+1)+(k+1)) n (m := m) (⟨0,0,initial b⟩,0,1)
    max high (settleCells (arity false false s) (step fresh))
  | .add x o, s, c, d, stack, high =>
    let u := arity true false s
    let z := build a n m o u c d stack
    let f := adding a ((k+1)+(k+1)) n m z.first z.second x (openTree o) z.rows
    max (settleTree a n m o u c d stack high) (settleCells z.archive (f fresh).1.1)
  | .drop x o, s, c, d, stack, high =>
    let u := arity true false s
    let z := build a n m o u c d stack
    let f := forgetting ((k+1)+(k+1)) n m z.first z.second x (openTree o) z.rows
    max (settleTree a n m o u c d stack high) (settleCells z.archive (f fresh).1.1)
  | .edge x y e o, s, c, d, stack, high =>
    let u := arity true false s
    let z := build a n m o u c d stack
    let f := branching ((k+1)+(k+1)) n m z.first z.second x (openTree o) z.rows
      y (orient k e.1 e.2).value
    max (settleTree a n m o u c d stack high) (settleCells z.archive (f fresh).1.1)
  | .join l r, s, c, d, stack, high =>
    let u := arity true true s
    let p := build a n m l u c d stack
    let saved := park p.first p.rows (rows_good m (openTree l)) p.trail.tape
    let q := build a n m r p.archive saved.clock p.second saved.tape
    let back := recover q.first (rows_good m (openTree l)) q.trail.tape
      (q.trail.restored.trans saved.stored)
    let f := joining a ((k+1)+(k+1)) n m back.clock q.second
      (openTree l) (openTree r) back.rows q.rows
    let left := settleTree a n m l u c d stack high
    let right := settleTree a n m r p.archive saved.clock p.second saved.tape left
    max right (settleCells q.archive (f fresh).1.1)

theorem settled_tree (a : Param b) (n m : ℕ) (o : Outline b k) (s : Archive)
    (c d : Clock b) (stack : List Bool) (high : ℕ) (h : Settled s high) :
    Settled (build a n m o s c d stack).archive (settleTree a n m o s c d stack high) := by
  induction o generalizing s c d stack high with
  | leaf =>
    rw [build,settleTree]
    apply settled_close
    exact settled_arity false false s high h
  | add _ o ih | drop _ o ih | edge _ _ _ o ih =>
    rw [build,settleTree]
    apply settled_close
    apply ih
    exact settled_arity true false s high h
  | join l r il ir =>
    rw [build,settleTree]
    apply settled_close
    apply ir
    apply il
    exact settled_arity true true s high h

/-- The archive stop and the three terminal units on release
cover rounding, including an empty output. -/
theorem settled_release (a : Archive) (xs : List Bool) (high : ℕ)
    (added : Adds ⟨[false],2⟩ xs a) (h : Settled a high) :
    high ≤ (release a []).cost := by
  have bits : a.bits = cells xs.reverse [false] := added.1
  simp only [Settled,release,bits,turn_plain,cells_length,List.length_reverse,
    List.length_cons,List.length_nil] at h ⊢
  omega

theorem settleTree_le (a : Param b) (n m : ℕ) (o : Outline b k) (c d : Clock b) :
    settleTree a n m o ⟨[false],2⟩ c d [] 0 ≤
      (release (build a n m o ⟨[false],2⟩ c d []).archive []).cost :=
  settled_release _ _ _ (build a n m o ⟨[false],2⟩ c d []).added
    (settled_tree a n m o ⟨[false],2⟩ c d [] 0 (by simp [Settled]))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.settled_tree
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.settled_release
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.settleTree_le
