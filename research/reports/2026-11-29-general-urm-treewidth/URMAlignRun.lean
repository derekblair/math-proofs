import URMAlignSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
open URMTreewidth Linker Linker.Producer
open KeyBits (tag)
open Stream.Returns (Head)
variable {α : Type}

/-- Merge the delivery tally with the filter tally at the
observer. The sink has a separate account. -/
def report (r : Head × Slots.Acc (α × ℕ)) : Head × Slots.Acc α :=
  let s := r.2
  (r.1,⟨s.value.1,s.left,s.right,s.work+s.value.2⟩)

def execute (t N d : ℕ) (c : Sink α) (tape : Tree (t+1) → List Bool) (x : Head) (z : α) :=
  (Slots.fromInput t N d (client (t+1) c) tape x (z,0)).map report

theorem execute_eq (t N d m : ℕ) (c : Sink α) (xs f : List Bool)
    (tape tail : Tree (t+1) → List Bool)
    (packed : ∀ u, tape u = TableTape.pack (keys m u) ++ tail u) (z : α) :
    let a : Head := ⟨tag t [],[]⟩
    let u := decoded t N d xs
    execute t N d c tape ⟨tag t xs,f⟩ z =
      some (⟨xs,(tag t []).reverse ++ f⟩,
        Slots.synced (t+1) (expected m c u z) (10*(t+1)+total (scheduled a m) u)) := by
  intro a u
  simp only [execute,Slots.input_eq t N d m xs f (client (t+1) c) tape tail packed,
    Option.map_some,visit_eq,report,Slots.synced,split_total,zero_add,add_assoc,a,u]

/-- A single sweep of the supplied child tables, including the
filter at every group. Neither child indices nor precomputed
masks or candidate codes are parameters of the running client. -/
theorem named {V : Type} [LinearOrder V] [Fintype V] (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) (c : Sink α) (f : List Bool)
    (tape tail : Tree (t+1) → List Bool)
    (packed : ∀ u, tape u = TableTape.pack (keys td.introEdges.card u) ++ tail u) (z : α) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let d := Nat.log 2 (Fintype.card V)
    let u := decoded t td.nodeCount d xs
    let w : Head := ⟨tag t [],[]⟩
    execute t td.nodeCount d c tape ⟨tag t xs,f⟩ z =
      some (⟨xs,(tag t []).reverse ++ f⟩,
        Slots.synced (t+1) (expected m c u z) (10*(t+1)+total (scheduled w m) u)) :=
  execute_eq t td.nodeCount (Nat.log 2 (Fintype.card V)) td.introEdges.card c
    (Allocation.namedInput B td a Q D) f tape tail packed z

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.execute_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Align.named
