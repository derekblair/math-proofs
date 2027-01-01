import URMTagLoad
import URMAssemblyStream

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.TableTape
variable {d : ℕ}

/-- Only the carry out of a decrement selects a successor. The saved
count is the updated source itself. Keep the old count for the row. -/
def advance (d : ℕ) (z : File) : File × List Event :=
  match z.pc with
  | .done => (z,[])
  | .outer =>
    let a := cloneWord d z.remaining z.scratch z.innerCount
    let b := changeBy d false a.1 a.2.1
    let es := a.2.2.2 ++ b.2.2.2 ++ [.test b.2.2.1]
    if b.2.2.1 then
      let c := cloneWord d z.left b.2.1 z.right
      (⟨.inner,b.1,c.1,a.2.2.1,c.2.2.1,c.2.1,z.tags⟩,es ++ c.2.2.2)
    else (⟨.done,b.1,z.left,a.2.2.1,z.right,b.2.1,z.tags⟩,es)
  | .inner =>
    let a := changeBy d false z.innerCount z.scratch
    let es := a.2.2.2 ++ [.test a.2.2.1]
    if a.2.2.1 then
      let b := emitWord d z.left a.2.1 z.tags
      let c := emitWord d z.right b.2.1 b.2.2.1
      let e := changeBy d true c.1 c.2.1
      (⟨.inner,z.remaining,b.1,a.1,e.1,e.2.1,c.2.2.1⟩,es ++ b.2.2.2 ++ c.2.2.2 ++ e.2.2.2)
    else
      let b := clear d a.1
      let c := clear d z.right
      let e := changeBy d true z.left a.2.1
      (⟨.outer,z.remaining,e.1,b.1,c.1,e.2.1,z.tags⟩,es ++ b.2 ++ c.2 ++ e.2.2.2)

inductive Steps (d : ℕ) : File → ℕ → File → List Event → Prop where
  | idle (x : File) : Steps d x 0 x []
  | next {x y z : File} {i : ℕ} {es fs : List Event} :
      x.pc ≠ .done → advance d x = (y,es) → Steps d y i z fs →
        Steps d x (i+1) z (es ++ fs)

theorem Steps.join {x y z : File} {i j : ℕ} {a b : List Event}
    (h : Steps d x i y a) (k : Steps d y j z b) : Steps d x (i+j) z (a ++ b) := by
  induction h with
  | idle => simpa only [zero_add,List.nil_append] using k
  | next active eq _ ih =>
    rw [Nat.succ_add,List.append_assoc]
    exact .next active eq (ih k)

/-- Determinism fixes both the continuation and the event prefix.
There is no active transition out of the terminal state. -/
theorem Steps.suffix {x u : File} {i : ℕ} {a : List Event} (part : Steps d x i u a)
    {n : ℕ} {z : File} {es : List Event} (run : Steps d x n z es) (done : z.pc = .done) :
    ∃ j b, Steps d u j z b ∧ i+j = n ∧ es = a ++ b := by
  revert n z es
  induction part with
  | idle =>
    intro n z es run _
    exact ⟨n,es,run,zero_add _,(List.nil_append es).symm⟩
  | next active h _ ih =>
    intro n z es run done
    cases run with
    | idle => exact (active done).elim
    | next _ e tail =>
      rw [h] at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨j,b,t,len,p⟩ := @ih _ _ _ tail done
      exact ⟨j,b,t,by omega,by rw [p,List.append_assoc]⟩

theorem decr_eq (x : Bus d) (g : List Bool) (len : g.length = d) :
    let z := (down x).value
    ∃ es, changeBy d false (word x) (empty g) =
      (word z.1,empty (List.ofFn z.1),z.2,es) ∧ Bill es (13*d+1) 0 := by
  rw [down_ripple]
  exact change_eq x false g len

theorem incr_eq (x : Bus d) (g : List Bool) (len : g.length = d) :
    ∃ c es, changeBy d true (word x) (empty g) =
      (word (up x),empty (List.ofFn (up x)),c,es) ∧ Bill es (13*d+1) 0 := by
  obtain ⟨es,h,b⟩ := change_eq x true g len
  unfold up
  rw [CounterTape.serial_eq]
  exact ⟨_,es,h,b⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.advance
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.Steps.join
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.Steps.suffix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.decr_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.incr_eq
