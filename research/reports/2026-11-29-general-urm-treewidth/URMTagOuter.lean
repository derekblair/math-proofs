import URMTagInner

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.TableTape
open Sequential.Serial.Ribbon.Spindle (cells)
variable {d : ℕ}

/-- This count includes the unconsumed copy made on the final
outer failure and the spent right endpoint and scratch tapes. -/
def size (z : File) := cells z.remaining + cells z.left + cells z.innerCount +
  cells z.right + cells z.scratch + cells z.tags

def full (d : ℕ) (s : List Bool) (z : File) : Prop :=
  z.pc = .done ∧ z.tags = Motion.fresh s ∧ size z = 5*d+s.length

theorem start_row (r x : Bus d) (f k g s : List Bool)
    (hf : f.length ≤ d) (hk : k.length = d) (hg : g.length ≤ d)
    (more : (down r).value.2 = true) :
    ∃ es, advance d (outside r x f k g s) =
      (inside (down r).value.1 x r x (List.ofFn x) s,es) ∧
      Bill es (33*d+2) ((d-g.length)+(d-f.length)) := by
  obtain ⟨a,ha,pa⟩ := clone_eq r g f hg hf
  obtain ⟨b,hb,pb⟩ := decr_eq r (List.ofFn r) List.length_ofFn
  obtain ⟨c,hc,pc⟩ := clone_eq x (List.ofFn (down r).value.1) k (by simp) hk.le
  have h := ((pa.join pb).join (testing true)).join pc
  refine ⟨_,?_,h.adjust (by omega) (by simp only [List.length_ofFn]; omega)⟩
  simp only [advance,outside,ha,hb,more,if_pos (rfl : true = true),if_true,hc,inside]

theorem finish_rows (r x : Bus d) (f k g s : List Bool)
    (hf : f.length ≤ d) (hk : k.length = d) (hg : g.length ≤ d)
    (stop : (down r).value.2 = false) :
    ∃ z es, advance d (outside r x f k g s) = (z,es) ∧ full d s z ∧
      Bill es (23*d+2) ((d-g.length)+(d-f.length)) := by
  obtain ⟨a,ha,pa⟩ := clone_eq r g f hg hf
  obtain ⟨b,hb,pb⟩ := decr_eq r (List.ofFn r) List.length_ofFn
  have h := (pa.join pb).join (testing false)
  refine ⟨⟨.done,word (down r).value.1,word x,word r,empty k,
    empty (List.ofFn (down r).value.1),Motion.fresh s⟩,_,?_,?_,h.adjust (by omega) (by omega)⟩
  · simp only [advance,outside,ha,hb,stop,Bool.false_eq_true,if_false]
  · refine ⟨rfl,rfl,?_⟩
    simp only [size,word,empty,Motion.fresh,cells,List.length_nil,List.length_ofFn,hk]
    omega

def loopWork (d n : ℕ) := count n*(46*d+3)+n*(63*d+5)+(23*d+2)

theorem loop_succ (d n : ℕ) :
    33*d+2+(rowWork d (n+1)+loopWork d n) = loopWork d (n+1) := by
  unfold loopWork rowWork
  rw [count]
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.start_row
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.finish_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.loop_succ
