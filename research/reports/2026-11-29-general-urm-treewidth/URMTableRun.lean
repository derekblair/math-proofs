import URMTableOrder
import URMCollectionCost

namespace URMChoice.Postorder
variable {K R : Type} [CommRing R] [DecidableEq K]

/-- Inspect exactly the raw lists that the ordinary recurrence collects. -/
def Checked (test : Rows K R → Prop) : Plan K R → Prop
  | .leaf xs => test xs
  | .unary g t => test (incoming (.unary g t)) ∧ Checked test t
  | .join g l r => test (incoming (.join g l r)) ∧ Checked test l ∧ Checked test r

variable {test : Rows K R → Prop} {cap : ℕ}

/-- A single operation removes its child tables and installs its result. -/
theorem single {op : Op K R} {args tail : Stack K R} {xs : Rows K R}
    (reduce : fire op args = some xs) (chk : test xs)
    (before : args.length + tail.length ≤ cap) (after : tail.length < cap) :
    Run test cap [op] (args ++ tail) (collect xs :: tail) :=
  .step reduce chk (by simpa only [List.length_append] using before) (.halt after)

/-- A postorder run is valid over any saved stack. At a join the
second subtree starts with one less available slot. -/
theorem execute (t : Plan K R) (ok : Checked test t) (s : Stack K R)
    (room : s.length + rank t < cap) :
    Run test cap (script t) s (table t :: s) := by
  induction t generalizing s with
  | leaf xs =>
    rw [rank, Nat.add_zero] at room
    exact single (args := []) (tail := s) (op := .start xs) rfl ok
      (by simp; omega) room
  | unary g t ih =>
    rw [rank] at room
    rw [script]
    refine (ih ok.2 s room).append ?_
    exact single (args := [table t]) (tail := s) (op := .one g) rfl ok.1
      (by simp; omega) (by omega)
  | join g l r hl hr =>
    rw [rank] at room
    rw [script]
    split
    next h =>
      have a := hl ok.2.1 s (by split at room <;> omega)
      have b := hr ok.2.2 (table l :: s) (by rw [List.length_cons]; split at room <;> omega)
      refine (a.append b).append ?_
      exact single (args := [table r,table l]) (tail := s) (op := .two false g) rfl ok.1
        (by simp; split at room <;> omega) (by omega)
    next h =>
      have a := hr ok.2.2 s (by split at room <;> omega)
      have b := hl ok.2.1 (table r :: s) (by rw [List.length_cons]; split at room <;> omega)
      refine (a.append b).append ?_
      exact single (args := [table l,table r]) (tail := s) (op := .two true g) rfl ok.1
        (by simp; split at room <;> omega) (by omega)

end URMChoice.Postorder

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice URMChoice.Postorder
variable {R : Type} [CommRing R] {b : ℕ}

theorem script_length (X : R) (t : Tree b) :
    (script (compile X t)).length = total (fun _ => 1) t := by
  induction t with
  | empty => rfl
  | add | drop | edge => simp_all only [compile,script,List.length_append,List.length_cons,
      List.length_nil,total]
  | join l r hl hr =>
    rw [compile,script,total]
    split <;> simp only [List.length_append,List.length_cons,List.length_nil,hl,hr] <;> omega

theorem compiled_leaves (X : R) (t : Tree b) :
    leaves (compile X t) ≤ total (fun _ => 1) t := by
  induction t <;> simp only [compile,leaves,total] <;> omega

end URMForestLift.Reduction.Summary.Bits.Program

#print axioms URMChoice.Postorder.single
#print axioms URMChoice.Postorder.execute
#print axioms URMForestLift.Reduction.Summary.Bits.Program.script_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.compiled_leaves
