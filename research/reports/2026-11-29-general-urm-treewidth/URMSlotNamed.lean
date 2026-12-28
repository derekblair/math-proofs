import URMSlotPrefix
import URMSlotSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
open URMTreewidth Linker Linker.Producer
open Stream.Returns (Head)
open KeyBits (tag tag_length)
variable {α V : Type} [LinearOrder V] [Fintype V]

/-- The old decoder still has its dimension arguments. It receives
the actual suffix. Neither scan clock is an argument, and a missing
stop prevents any child callback. -/
def fromInput (t N d : ℕ) (c : Client α) (tape : Tree (t+1) → List Bool) (x : Head) (z : α) :
    Option (Head × Acc α) :=
  let y := splitInput x
  match y.1.pc with
  | .done true =>
    let u := decoded t N d y.1.source.live
    some (y.1.source,sweep y.1.param c tape u ⟨z,y.1.first.live,y.1.second.live,y.2.2⟩)
  | _ => none

theorem input_eq (t N d m : ℕ) (xs f : List Bool) (c : Client α)
    (tape tail : Tree (t+1) → List Bool)
    (packed : ∀ u, tape u = TableTape.pack (keys m u) ++ tail u) (z : α) :
    let a : Head := ⟨tag t [],[]⟩
    let u := decoded t N d xs
    fromInput t N d c tape ⟨tag t xs,f⟩ z =
      some (⟨xs,(tag t []).reverse ++ f⟩,
        synced (t+1) (reference m c u z) (10*(t+1)+total (nodeFee a m) u)) := by
  intro a u
  have ha : a.live.length = t+1 := by simp only [a,tag_length,List.length_nil,add_zero]
  simp only [fromInput,split_eq,ready]
  exact congrArg (fun s => some (Head.mk xs ((tag t []).reverse ++ f),s))
    (sweep_eq a ha m c tape tail packed u z (10*(t+1)))

/-- Add a single unary header to the old named input. Assume the
same packed child tables used in the schedule estimate. The observed
work covers splitting, scans, markers, dimensions and row delivery,
including pair compatibility. The callback itself is unrestricted. -/
theorem named (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V))
    (f : List Bool) (c : Client α) (tape tail : Tree (t+1) → List Bool)
    (packed : ∀ u, tape u = TableTape.pack (keys td.introEdges.card u) ++ tail u) (z : α) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let d := Nat.log 2 (Fintype.card V)
    let w : Head := ⟨tag t [],[]⟩
    let u := decoded t td.nodeCount d xs
    ∃ p, fromInput t td.nodeCount d c tape ⟨tag t xs,f⟩ z =
      some (⟨xs,(tag t []).reverse ++ f⟩,synced (t+1) (reference m c u z) p) ∧
      p ≤ 10*(t+1)+total (scheduled w m) u := by
  intro m xs d w u
  exact ⟨_,input_eq t td.nodeCount d m xs f c tape tail packed z,
    Nat.add_le_add_left (sweep_le w m u) _⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.input_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.named
