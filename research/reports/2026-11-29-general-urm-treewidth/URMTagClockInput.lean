import URMTagClockRows
import URMPreorderMotion
import URMFeedPair

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.Stream.Returns (Head)
open Linker.Producer
open Sequential.Serial.Ribbon.Spindle (cells)
variable {d : ℕ}

/-- Read the restored vertex word at the same port width as
the allocator. Retain the spent input including all old cells. -/
def supply (d : ℕ) (w : Head) : Head × List Bool × ℕ :=
  let a := Preorder.name d w
  (a.2,rows a.1 (digits d 0) [] (3*d))

theorem supply_eq (q : ℕ) (fit : q < 2^d) (w : Head)
    (eq : w.live = List.ofFn (digits d q)) :
    supply d w =
      (⟨[],w.live.reverse ++ w.free⟩,(words (pairTags d q).value).reverse,
        2*(count q*(d+d))+q*(5*d)+excess d q (count q)) := by
  obtain ⟨l,f⟩ := w
  change l = _ at eq
  subst l
  have read := Preorder.name_eq (digits d q) [] f
  rw [List.append_nil] at read
  simp only [supply,read,generate_eq q fit]

theorem consume (xs f : List Bool) :
    Motion.Path ⟨xs,f⟩ (2*xs.length) ⟨[],xs.reverse ++ f⟩ := by
  induction xs generalizing f with
  | nil => exact .idle _
  | cons x xs ih =>
    rw [List.length_cons,show 2*(xs.length+1) = 2+2*xs.length by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .chain (.read x xs f) (ih (x::f))

/-- The previous fork returns the original head. Loading it
does not allocate a fresh copy of the word. The write path
covers the stack of bits actually passed to the bank. -/
def Loaded (d q : ℕ) (w : Head) : Prop :=
  let z := supply d w
  let T := count q*(d+d)
  (Forest.CodeGen.Emit.Feed.clock w).kept = w ∧
    Motion.Path w (2*d) z.1 ∧ z.1.live = [] ∧ cells z.1 = cells w ∧
    Motion.Path (Motion.fresh []) (2*T) (Motion.fresh z.2.1) ∧
    z.2.1.length = T ∧ z.2.2 = 2*T+q*(5*d)+excess d q (count q) ∧
    (∀ x i, Motion.Path x i z.1 → cells x ≤ cells w) ∧
    (∀ x i, Motion.Path x i (Motion.fresh z.2.1) → cells x ≤ T)

theorem loaded (q : ℕ) (fit : q < 2^d) (w : Head)
    (eq : w.live = List.ofFn (digits d q)) : Loaded d q w := by
  have len : w.live.length = d := by rw [eq,List.length_ofFn]
  have path := consume w.live w.free
  rw [len] at path
  have push := Motion.sending (words (pairTags d q).value) []
  rw [send_eq,List.append_nil,words_length,tags_length] at push
  have size : cells ⟨[],w.live.reverse ++ w.free⟩ = cells w := by simp [cells]
  have tags : (words (pairTags d q).value).reverse.length = count q*(d+d) := by
    rw [List.length_reverse,words_length,tags_length]
  unfold Loaded
  rw [supply_eq q fit w eq]
  refine ⟨(Forest.CodeGen.Emit.Feed.clock_eq w).1,path,rfl,size,push,tags,rfl,?_,?_⟩
  · intro x i h
    exact h.grows.trans size.le
  · intro x i h
    apply h.grows.trans
    simp only [Motion.fresh,cells,tags,List.length_nil,add_zero,le_refl]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.supply_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.consume
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.loaded
