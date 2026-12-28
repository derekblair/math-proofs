import URMDirectCallbacks

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
open Linker.Producer
variable {t k m : ℕ} (a : Param (t+1)) (n : ℕ)

theorem clock_eq (c d : Clock (t+1)) : c = d :=
  Subtype.ext (c.property.trans d.property.symm)

def standard (m : ℕ) (o : Label t k) : Source (keys m (openTree o)) :=
  ⟨TableTape.packed _,rfl⟩

theorem visit_rows (m : ℕ) (o : Label t k) (s : Archive) :
    (visit n m o s).rows = standard m o := Subtype.ext (visit n m o s).rows.property

theorem left_eq (o : Label t k) (s : Archive) (c d : Clock (t+1))
    (os : List (Label t k)) (p : ℕ) :
    atLeft (readyAt m o s c d os p) =
      idle m s c d (o::os) (p+oneWay (keys m (openTree o))) := by
  let y := park c (standard m o) (rows_good m (openTree o)) (pending m os)
  change Engine.mk (m := m) s y.clock d (o::os) y.tape y.stored (p+y.work) none = _
  have aux (xs : List Bool) (h : xs = pending m (o::os)) :
      Engine.mk s c d (o::os) xs h (p+oneWay (keys m (openTree o))) none =
        idle m s c d (o::os) (p+oneWay (keys m (openTree o))) := by
    subst xs
    rfl
  rw [clock_eq y.clock c,y.paid]
  exact aux y.tape y.stored

theorem right_eq (l r : Label t k) (s : Archive) (c d : Clock (t+1))
    (os : List (Label t k)) (p : ℕ) :
    atRight a n (readyAt m r s c d (l::os) p) =
      readyAt m (.join l r)
        (settle s (cross (standard m l) (standard m r)
          (rows_good m (openTree l)) (rows_good m (openTree r))
          (emitJoin ((k+1)+(k+1)) n m) fresh) []).2 c d os
        (p+oneWay (keys m (openTree l))+nodeFee a m (.join (openTree l) (openTree r))) := by
  let y := recover c (rows_good m (openTree l)) (s := pending m os)
    (pending m (l::os)) rfl
  simp only [atRight,readyAt,finish_eq,openTree]
  rw [clock_eq y.clock c,recovered_eq y (standard m l),y.paid] <;> rfl

/-- The structural observation returns the same archive including
its meter, the packed table, the client bill and both slot clocks.
A left result survives only via the waiting tape and its label. -/
theorem fold_writer (o : Label t k) (s : Archive) (c d : Clock (t+1))
    (os : List (Label t k)) (p : ℕ) :
    fold (writer a n k m) o (idle m s c d os p) =
      readyAt m o (visit n m o s).archive c d os
        (p+total (nodeFee a m) (openTree o)+delay m (openTree o)) := by
  induction o generalizing s os p with
  | leaf =>
    simp only [fold,writer,atLeaf,finish_eq,idle,visit,complete,openTree,total,delay,add_zero]
    <;> rfl
  | add i o ih | drop i o ih =>
    rw [fold]
    have child : fold (writer a n k m) o ((writer a n k m).enterOne (idle m s c d os p)) = _ :=
      ih (arity true false s) os p
    rw [child,visit]
    simp only [writer,atOne,readyAt,slot_eq,dif_pos (rfl : ([] : List Bool) = []),
      Bool.false_eq_true,if_false,if_pos (rfl : true = true),finish_eq,complete,openTree,total,delay,
      visit_rows,standard]
    <;> congr 1 <;> omega
  | edge i j e o ih =>
    rw [fold]
    have child : fold (writer a n k m) o ((writer a n k m).enterOne (idle m s c d os p)) = _ :=
      ih (arity true false s) os p
    rw [child,visit]
    simp only [writer,atEdge,readyAt,slot_eq,endpoints_eq,
      dif_pos (rfl : ([] : List Bool) = []),finish_eq,complete,openTree,total,delay,
      visit_rows,standard]
    <;> congr 1 <;> omega
  | join l r il ir =>
    rw [fold]
    change atRight a n (fold (writer a n k m) r (atLeft (fold (writer a n k m) l
      (idle m (arity true true s) c d os p)))) = _
    rw [il,left_eq,ir,right_eq,visit]
    simp only [complete,visit_rows,openTree,total,delay]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.clock_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.visit_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.left_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.right_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control.fold_writer
