import URMDirectClose

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Linker Linker.Template Linker.Producer Dense
variable {b k : ℕ}

/-- One traversal of the outline. Generate every table from
the layer's emitted pile and supply it directly to its parent.
Only the left result waits while a join visits the right subtree. -/
def build (a : Param b) (n m : ℕ) : (o : Outline b k) → (s : Archive) →
    Clock b → Clock b → (stack : List Bool) →
    Result a m (openTree o) s (tape (description n m o)) stack
  | .leaf, s, c, d, stack =>
    let w := (k+1)+(k+1)
    let step := emitFixed w n (m := m) (⟨0,0,initial b⟩,0,1)
    close a m .empty (arity_adds false false s) 0
      (fun z => ((step z,0),c,d)) step (fun _ => rfl)
      (leaf_ready b w n m) rfl (by rw [zero_add,total]) (startTrail b stack)
  | .add x o, s, c, d, stack =>
    let w := (k+1)+(k+1)
    let y := build a n m o (arity true false s) c d stack
    close a m (.add x (openTree o)) (join_adds (arity_adds true false s) y.added) y.work
      (adding a w n m y.first y.second x (openTree o) y.rows)
      (single y.rows (rows_good m (openTree o)) (emitAdd w n m x))
      (by intro z; rw [adding_eq] <;> rfl)
      (add_ready w n m x (openTree o) y.rows)
      (by simp only [description,tape,List.cons_append,List.nil_append,List.append_assoc])
      (by rw [y.paid,total]) y.trail
  | .drop x o, s, c, d, stack =>
    let w := (k+1)+(k+1)
    let y := build a n m o (arity true false s) c d stack
    close a m (.drop x (openTree o)) (join_adds (arity_adds true false s) y.added) y.work
      (forgetting w n m y.first y.second x (openTree o) y.rows)
      (single y.rows (rows_good m (openTree o)) (emitForget w n m x))
      (by intro z; rw [forgetting_eq a] <;> rfl)
      (forget_ready w n m x (openTree o) y.rows)
      (by simp only [description,tape,List.cons_append,List.nil_append,List.append_assoc])
      (by rw [y.paid,total]) y.trail
  | .edge x y e o, s, c, d, stack =>
    let w := (k+1)+(k+1)
    let z := build a n m o (arity true false s) c d stack
    let u := (orient k e.1 e.2).value
    close a m (.edge x y false true 0 (openTree o))
      (join_adds (arity_adds true false s) z.added) z.work
      (branching w n m z.first z.second x (openTree o) z.rows y u)
      (single z.rows (rows_good m (openTree o)) (decideEdge n m u x y))
      (by intro v; rw [branching_eq a] <;> rfl)
      (edge_ready n m u x y (openTree o) z.rows)
      (by simp only [u,description,tape,List.cons_append,List.nil_append,List.append_assoc])
      (by rw [z.paid,total]) z.trail
  | .join l r, s, c, d, stack =>
    let w := (k+1)+(k+1)
    let p := build a n m l (arity true true s) c d stack
    let saved := park p.first p.rows (rows_good m (openTree l)) p.trail.tape
    let q := build a n m r p.archive saved.clock p.second saved.tape
    let back := recover q.first (rows_good m (openTree l)) q.trail.tape
      (q.trail.restored.trans saved.stored)
    close a m (.join (openTree l) (openTree r))
      (join_adds (join_adds (arity_adds true true s) p.added) q.added) (p.work+q.work)
      (joining a w n m back.clock q.second (openTree l) (openTree r) back.rows q.rows)
      (cross p.rows q.rows (rows_good m (openTree l)) (rows_good m (openTree r)) (emitJoin w n m))
      (by intro z; rw [joining_eq,recovered_eq back p.rows] <;> rfl)
      (join_ready w n m (openTree l) (openTree r) p.rows q.rows)
      (by simp only [description,tape,List.cons_append,List.nil_append,List.append_assoc])
      (by rw [p.paid,q.paid,total])
      (finishTrail m (openTree l) (openTree r) p.trail saved q.trail back q.rows)

theorem build_spec (a : Param b) (n m : ℕ) (o : Outline b k) (s : Archive) (c d : Clock b)
    (stack : List Bool) :
    let z := build a n m o s c d stack
    z.rows.val = (wordProduce n m o).val.value.value.rows ∧
      Adds s (tape (description n m o)) z.archive ∧
      z.first = c ∧ z.second = d ∧ z.work = total (nodeFee a m) (openTree o) ∧
      z.trail.tape = stack ∧ z.trail.work = delay m (openTree o) ∧
      z.trail.high ≤ stack.length + rightDepth (openTree o)*CodeGen.Roster.Resident.residentLimit b 0 := by
  intro z
  refine ⟨?_,z.added,Subtype.ext (z.first.property.trans c.property.symm),
    Subtype.ext (z.second.property.trans d.property.symm),z.paid,z.trail.restored,z.trail.paid,z.trail.fits⟩
  rw [wordProduce_eq]
  exact z.rows.property.trans (produce_rows n m o).symm

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.build_spec
