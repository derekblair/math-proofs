import URMForestInput
import URMStreamWordTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open URMTreewidth Linker Linker.Producer Sequential

/-- The front end and the linker are shared. Only the intermediate
producer changes. Add the width gates once, outside the original
render, comparison and program charges. -/
def wordRead (t B N q m : ℕ) (xs : List Bool) : Tally (Allocation.Run m) :=
  let z := slotInput t N q xs
  let k := Nat.log 2 q
  let c := readOutline t k N z.1
  let p := (Stream.wordProduce (Nat.log 2 m + 1 + B) m c.value).val
  let a := finishSlotted t B N q m k c p.value
  ⟨⟨a.value,z.2⟩,a.gates+p.gates,a.traffic,a.control⟩

theorem wordRead_eq (t B N q m : ℕ) (xs : List Bool) :
    let a := Forest.read t B N q m xs
    let tree := decoded t N (Nat.log 2 q) xs
    wordRead t B N q m xs =
      ⟨a.value,a.gates+total (TableTape.nodeWidth m) tree,a.traffic,a.control⟩ := by
  simp only [wordRead,Stream.wordProduce_eq,Forest.read,slotted,slotInput,decoded]

variable {V : Type} [LinearOrder V] [Fintype V]

def wordPrepare (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  wordRead t B td.nodeCount (Fintype.card V) td.introEdges.card (Allocation.namedInput B td a Q D)

theorem wordPrepare_eq (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :
    (wordPrepare t B td a Q D).value = Allocation.prepare t B td a Q D := by
  rw [wordPrepare,wordRead_eq]
  exact Forest.prepare_eq t B td a Q D

variable {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem wordPrepare_bounds (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    let b := t+1
    let z := wordPrepare t B td a Q D
    let p := z.value.result.value
    let slots := td.nodeCount * TableTape.layerLimit b
    z.gates ≤ p.visits * visitLimit b +
      TableTape.widthLimit b * (td.nodeCount * 2^(attemptBits b+attemptBits b)) ∧
    z.traffic ≤ p.visits * CodeGen.trafficLimit b + slots * TableTape.transfers b ∧
    z.control ≤ p.visits * 7 + slots * TableTape.insertTests b + p.transfers := by
  let tree := decoded t td.nodeCount (Nat.log 2 (Fintype.card V))
    (Allocation.namedInput B td a Q D)
  have cap := total_bound _ _ (TableTape.nodeWidth_bound td.introEdges.card) tree
  have nodes : total (fun _ => 1) tree = td.nodeCount := decoded_nodes valid B a Q D
  rw [nodes,mul_left_comm td.nodeCount] at cap
  obtain ⟨gates,traffic,control⟩ := prepare_bounds valid B a Q D
  simp only [wordPrepare,wordRead_eq]
  exact ⟨Nat.add_le_add gates cap,traffic,control⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.wordRead_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.wordPrepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.wordPrepare_bounds
