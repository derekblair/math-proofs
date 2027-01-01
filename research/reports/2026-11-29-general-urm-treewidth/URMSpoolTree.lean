import URMSpoolLayer

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open Linker Linker.Template Linker.Producer Dense
variable {b k : ℕ}

/-- Emit the arity at entry and both frames on return. Reuse a
single archive even at a join. Only completed tables wait across
the recursive calls. The local bank starts after both children. -/
def visit (n m : ℕ) : (o : Outline b k) → (a : Archive) →
    Built m (openTree o) a (tape (description n m o))
  | .leaf, a =>
    complete m .empty (arity_adds false false a)
      (emitFixed ((k+1)+(k+1)) n (m := m) (⟨0,0,initial b⟩,0,1))
      (leaf_ready b ((k+1)+(k+1)) n m) rfl
  | .add x c, a =>
    let z := visit n m c (arity true false a)
    complete m (.add x (openTree c)) (join_adds (arity_adds true false a) z.added)
      (single z.rows (rows_good m (openTree c)) (emitAdd ((k+1)+(k+1)) n m x))
      (add_ready ((k+1)+(k+1)) n m x (openTree c) z.rows)
      (by simp only [description,tape,List.cons_append,List.nil_append,List.append_assoc])
  | .drop x c, a =>
    let z := visit n m c (arity true false a)
    complete m (.drop x (openTree c)) (join_adds (arity_adds true false a) z.added)
      (single z.rows (rows_good m (openTree c)) (emitForget ((k+1)+(k+1)) n m x))
      (forget_ready ((k+1)+(k+1)) n m x (openTree c) z.rows)
      (by simp only [description,tape,List.cons_append,List.nil_append,List.append_assoc])
  | .edge x y e c, a =>
    let z := visit n m c (arity true false a)
    let u := (orient k e.1 e.2).value
    complete m (.edge x y false true 0 (openTree c)) (join_adds (arity_adds true false a) z.added)
      (single z.rows (rows_good m (openTree c)) (decideEdge n m u x y))
      (edge_ready n m u x y (openTree c) z.rows)
      (by simp only [u,description,tape,List.cons_append,List.nil_append,List.append_assoc])
  | .join l r, a =>
    let p := visit n m l (arity true true a)
    let q := visit n m r p.archive
    complete m (.join (openTree l) (openTree r))
      (join_adds (join_adds (arity_adds true true a) p.added) q.added)
      (cross p.rows q.rows (rows_good m (openTree l)) (rows_good m (openTree r))
        (emitJoin ((k+1)+(k+1)) n m))
      (join_ready ((k+1)+(k+1)) n m (openTree l) (openTree r) p.rows q.rows)
      (by simp only [description,tape,List.cons_append,List.nil_append,List.append_assoc])

theorem visit_spec (n m : ℕ) (o : Outline b k) (a : Archive) :
    let z := visit n m o a
    z.rows.val = (wordProduce n m o).val.value.value.rows ∧
      Adds a (tape (description n m o)) z.archive := by
  refine ⟨?_,(visit n m o a).added⟩
  rw [wordProduce_eq]
  exact (visit n m o a).rows.property.trans (produce_rows n m o).symm

/-- One whole-archive reversal. Its destination can already hold a
suffix, which is neither traversed nor included in the charge. -/
def release (a : Archive) (tail : List Bool) := turn false a.bits tail a.cost

theorem release_spec (a : Archive) (xs tail : List Bool) (h : Adds ⟨[false],2⟩ xs a) :
    (release a tail).out = xs ++ tail ∧ (release a tail).rest = [] ∧
      (release a tail).cost ≤ 40*xs.length+5 := by
  have bound : a.cost ≤ 2+33*xs.length := h.2
  have eq : a.bits = cells xs.reverse [false] := h.1
  simp only [release,eq,turn_plain,List.reverse_reverse,List.length_reverse]
  exact ⟨rfl,rfl,by omega⟩

def generate (n m : ℕ) (o : Outline b k) (tail : List Bool) :=
  release (visit n m o ⟨[false],2⟩).archive tail

theorem generate_spec (n m : ℕ) (o : Outline b k) (tail : List Bool) :
    let a := generate n m o tail
    let w := (wordProduce n m o).val.value.value.script tail
    a.out = w.1 ∧ a.rest = [] ∧ a.cost ≤ 40*w.2+5 := by
  simp only [wordProduce_eq,write_eq]
  exact release_spec _ _ tail (visit n m o ⟨[false],2⟩).added

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.visit_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.release_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.generate_spec
