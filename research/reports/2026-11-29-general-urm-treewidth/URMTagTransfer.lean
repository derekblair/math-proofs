import URMTagEvents

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.Stream.Returns (Head putBit)
open Forest.Stream.OperandTape (vacate)

/-- Width-indexed straight line transfers. The extra output of split
gets the same bit by a second, separately paid write. -/
def turn : ℕ → Head → Head → Head × Head × List Event
  | 0, s, t => (s,t,[])
  | _+1, ⟨[],f⟩, t => (⟨[],f⟩,t,[.short])
  | n+1, ⟨x::xs,f⟩, t =>
    let z := turn n ⟨xs,x::f⟩ (putBit x t)
    (z.1,z.2.1,.pop x :: write x t :: z.2.2)

def splitTo : ℕ → Head → Head → Head → Head × Head × Head × List Event
  | 0, s, t, u => (s,t,u,[])
  | _+1, ⟨[],f⟩, t, u => (⟨[],f⟩,t,u,[.short])
  | n+1, ⟨x::xs,f⟩, t, u =>
    let z := splitTo n ⟨xs,x::f⟩ (putBit x t) (putBit x u)
    (z.1,z.2.1,z.2.2.1,.pop x :: write x t :: write x u :: z.2.2.2)

theorem turn_eq (xs f t g : List Bool) :
    ∃ es, turn xs.length ⟨xs,f⟩ ⟨t,g⟩ =
      (⟨[],xs.reverse ++ f⟩,⟨xs.reverse ++ t,vacate xs g⟩,es) ∧
      Bill es (4*xs.length) (xs.length-g.length) := by
  induction xs generalizing f t g with
  | nil => exact ⟨[],rfl,by simp [Bill,work,gain]⟩
  | cons x xs ih =>
    obtain ⟨es,e,b⟩ := ih (x::f) (x::t) g.tail
    refine ⟨.pop x :: write x ⟨t,g⟩ :: es,?_,?_⟩
    · simp only [List.length_cons,turn,putBit,e,List.reverse_cons,List.append_assoc,
        List.singleton_append,vacate]
      <;> rfl
    · have h := (b.push x t g).pop x
      rw [List.length_tail] at h
      rw [List.length_cons]
      exact h.adjust (by omega) (by omega)

theorem split_eq (xs f t g u k : List Bool) :
    ∃ es, splitTo xs.length ⟨xs,f⟩ ⟨t,g⟩ ⟨u,k⟩ =
      (⟨[],xs.reverse ++ f⟩,⟨xs.reverse ++ t,vacate xs g⟩,
        ⟨xs.reverse ++ u,vacate xs k⟩,es) ∧
      Bill es (6*xs.length) ((xs.length-g.length)+(xs.length-k.length)) := by
  induction xs generalizing f t g u k with
  | nil => exact ⟨[],rfl,by simp [Bill,work,gain]⟩
  | cons x xs ih =>
    obtain ⟨es,e,b⟩ := ih (x::f) (x::t) g.tail (x::u) k.tail
    refine ⟨.pop x :: write x ⟨t,g⟩ :: write x ⟨u,k⟩ :: es,?_,?_⟩
    · simp only [List.length_cons,splitTo,putBit,e,List.reverse_cons,List.append_assoc,
        List.singleton_append,vacate]
      <;> rfl
    · have h := ((b.push x u k).push x t g).pop x
      simp only [List.length_tail] at h
      rw [List.length_cons]
      exact h.adjust (by omega) (by omega)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.turn
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.splitTo
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.turn_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.split_eq
