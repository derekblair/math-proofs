import URMPeakTree
import URMAlignRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident
open URMTreewidth Linker Linker.Producer KeyBits
open Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)

/-- Keep every supplied packed table, even during setup. During the
walk also keep the input head, including the stale prefix. The
selected simultaneous cuts can count a table twice. -/
def sample (t : ℕ) (xs f : List Bool) (tape : Tree (t+1) → List Bool)
    (u : Tree (t+1)) (i j k : ℕ) :=
  let h : Head := ⟨tag t xs,f⟩
  let p := Slots.room (Slots.pause k (Slots.start h))
  let s := (Slots.splitInput h).1
  resident tape u + max p (cells s.source+treeCut s.param i j tape u)

def reserve (b n r : ℕ) := n*residentLimit b r+2*b+activeLimit b r

theorem sample_le (t m r : ℕ) (xs f : List Bool) (tape tail : Tree (t+1) → List Bool)
    (packed : ∀ u, tape u = TableTape.pack (keys m u) ++ tail u)
    (short : ∀ u, (tail u).length ≤ r) (u : Tree (t+1)) (i j k : ℕ) :
    sample t xs f tape u i j k ≤ xs.length+f.length+reserve (t+1) (total (fun _ => 1) u) r := by
  let a : Head := ⟨tag t [],[]⟩
  have ha : a.live.length = t+1 := by simp only [a,tag_length,List.length_nil,add_zero]
  have tr := tree_le m a i j tape tail r packed short ha u
  have tables := resident_le m tape tail r packed short u
  have start := Slots.split_space t xs f k
  simp only [sample,Slots.split_eq,Slots.ready,reserve,cells,List.length_append,
    List.length_reverse,tag_length,List.length_nil,a,activeLimit] at tr ⊢
  omega

theorem named_le {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (f : List Bool) (tape tail : Tree (t+1) → List Bool)
    (packed : ∀ u, tape u = TableTape.pack (keys td.introEdges.card u) ++ tail u)
    (r : ℕ) (short : ∀ u, (tail u).length ≤ r) (i j k : ℕ) :
    let xs := Allocation.namedInput B td a Q D
    let u := decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
    sample t xs f tape u i j k ≤ xs.length+f.length+reserve (t+1) td.nodeCount r := by
  intro xs u
  have h := sample_le t td.introEdges.card r xs f tape tail packed short u i j k
  have n : total (fun _ => 1) u = td.nodeCount := decoded_nodes valid B a Q D
  rw [n] at h
  exact h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident.sample_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Resident.named_le
