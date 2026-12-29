import URMTagRipple

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.Stream.Returns (Head)
variable {d : ℕ}

/-- Duplicate on the return pass to restore both words least
significant bit first. To emit instead, duplicate on the outward pass. -/
def cloneWord (d : ℕ) (src tmp dst : Head) : Head × Head × Head × List Event :=
  let z := turn d src tmp
  let a := splitTo d z.2.1 z.1 dst
  (a.2.1,a.1,a.2.2.1,z.2.2 ++ a.2.2.2)

def emitWord (d : ℕ) (src tmp dst : Head) : Head × Head × Head × List Event :=
  let z := splitTo d src tmp dst
  let a := turn d z.2.1 z.1
  (a.2.1,a.1,z.2.2.1,z.2.2.2 ++ a.2.2)

/-- A full word and an exhausted scratch head exchange places. -/
theorem swap_eq (xs g : List Bool) (len : xs.length = d) (fit : g.length ≤ d) :
    ∃ es, turn d (Motion.fresh xs) (empty g) =
      (empty xs.reverse,Motion.fresh xs.reverse,es) ∧ Bill es (4*d) (d-g.length) := by
  obtain ⟨es,h,b⟩ := turn_eq xs [] [] g
  simp only [vacated xs g (by omega),List.append_nil,len] at h b
  exact ⟨es,h,b⟩

theorem clone_eq (x : Bus d) (g f : List Bool) (fit : g.length ≤ d) (le : f.length ≤ d) :
    ∃ es, cloneWord d (word x) (empty g) (empty f) =
      (word x,empty (List.ofFn x),word x,es) ∧ Bill es (10*d) ((d-g.length)+(d-f.length)) := by
  let xs := List.ofFn x
  have len : xs.length = d := List.length_ofFn
  have rev : xs.reverse.length = d := by rw [List.length_reverse,len]
  obtain ⟨a,h,b⟩ := swap_eq xs g len fit
  obtain ⟨e,k,r⟩ := split_eq xs.reverse [] [] xs.reverse [] f
  simp only [rev,List.append_nil,List.reverse_reverse,
    vacated xs.reverse xs.reverse le_rfl,vacated xs.reverse f (by omega)] at k r
  refine ⟨a ++ e,?_,(b.join r).adjust (by omega) (by omega)⟩
  change turn d (word x) (empty g) = (empty xs.reverse,Motion.fresh xs.reverse,a) at h
  simp only [cloneWord,h]
  simp only [Motion.fresh,empty,k] <;> rfl

theorem emit_eq (x : Bus d) (g dst : List Bool) (fit : g.length = d) :
    ∃ es, emitWord d (word x) (empty g) (Motion.fresh dst) =
      (word x,empty (List.ofFn x),Motion.fresh ((List.ofFn x).reverse ++ dst),es) ∧
      Bill es (10*d) d := by
  let xs := List.ofFn x
  have len : xs.length = d := List.length_ofFn
  have rev : xs.reverse.length = d := by rw [List.length_reverse,len]
  obtain ⟨a,h,b⟩ := split_eq xs [] [] g dst []
  simp only [len,List.append_nil,List.length_nil,
    vacated xs g (by omega),vacated xs [] (Nat.zero_le _)] at h b
  obtain ⟨e,k,r⟩ := swap_eq xs.reverse xs.reverse rev rev.le
  rw [List.reverse_reverse] at k
  refine ⟨a ++ e,?_,(b.join r).adjust (by omega) (by omega)⟩
  change splitTo d (word x) (empty g) (Motion.fresh dst) =
    (empty xs.reverse,Motion.fresh xs.reverse,Motion.fresh (xs.reverse ++ dst),a) at h
  simp only [emitWord,h,k] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.cloneWord
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.emitWord
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.swap_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.clone_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.emit_eq
