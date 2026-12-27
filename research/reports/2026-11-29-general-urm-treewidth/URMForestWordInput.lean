import URMForestInput
import URMStreamWordTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open URMTreewidth Linker Linker.Producer Sequential

/-- Add the arithmetic of the child scans, raw pops and insertion
probes outside the render, comparison and program charges. Only
the insertion probes already included their carry decisions. -/
def wordRead (t B N q m : ℕ) (xs : List Bool) : Tally (Allocation.Run m) :=
  let z := slotInput t N q xs
  let k := Nat.log 2 q
  let c := readOutline t k N z.1
  let p := (Stream.wordProduce (Nat.log 2 m + 1 + B) m c.value).val
  let a := finishSlotted t B N q m k c p.value
  ⟨⟨a.value,z.2⟩,a.gates+p.gates,a.traffic,a.control+p.tests⟩

theorem wordRead_eq (t B N q m : ℕ) (xs : List Bool) :
    let a := Forest.read t B N q m xs
    let tree := decoded t N (Nat.log 2 q) xs
    wordRead t B N q m xs =
      ⟨a.value,a.gates+total (Stream.readerGates m) tree,a.traffic,
        a.control+total (TableTape.Child.nodeTests m) tree⟩ := by
  simp only [wordRead,Stream.wordProduce_eq,Forest.read,slotted,slotInput,decoded]

/-- On arbitrary input, count the nodes actually decoded. The
linker's framing tests can still use its transfer allowance. -/
theorem wordRead_bound (t B N q m : ℕ) (xs : List Bool) :
    let b := t+1
    let z := wordRead t B N q m xs
    let p := z.value.result.value
    let D := total (fun _ => 1) (decoded t N (Nat.log 2 q) xs)
    let slots := D * TableTape.layerLimit b
    z.gates ≤ p.visits * (visitLimit b + 5*TableTape.Raw.gateLimit b) +
      TableTape.widthLimit b * (D * 2^(attemptBits b+attemptBits b)) ∧
    z.traffic ≤ p.visits * CodeGen.trafficLimit b + slots * TableTape.transfers b ∧
    z.control ≤ p.visits * 7 + slots * TableTape.insertTests b + p.transfers := by
  let k := Nat.log 2 q
  let n := Nat.log 2 m + 1 + B
  let c := readOutline t k N (slotInput t N q xs).1
  let d := readDense (k+1) q n c.rest
  let a := (Stream.wordProduce n m c.value).val
  let w := a.value.value.script []
  let z := Stream.link t N (d.value.value.length - m) m (pairs c.value) d.value.value w.1
  obtain ⟨cap,gates,traffic,control⟩ := Stream.wordProduce_bound n m c.value
  have tests : z.tests ≤ w.2 + z.out.reads := z.small.trans (Nat.le_add_left _ _)
  have bill {x y v r s u : ℕ} (h : x ≤ v*r) (j : y ≤ v*s+u) : x+y ≤ v*(r+s)+u := by
    rw [mul_add,add_assoc]
    exact Nat.add_le_add h j
  have combine {x y r s u : ℕ} (h : x+r ≤ s) (j : y ≤ u) : x+y+r ≤ s+u := by omega
  exact ⟨bill gates cap,traffic,combine control tests⟩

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
    z.gates ≤ p.visits * (visitLimit b + 5*TableTape.Raw.gateLimit b) +
      TableTape.widthLimit b * (td.nodeCount * 2^(attemptBits b+attemptBits b)) ∧
    z.traffic ≤ p.visits * CodeGen.trafficLimit b + slots * TableTape.transfers b ∧
    z.control ≤ p.visits * 7 + slots * TableTape.insertTests b + p.transfers := by
  simpa only [wordPrepare,decoded_nodes valid B a Q D] using
    wordRead_bound t B td.nodeCount (Fintype.card V) td.introEdges.card
      (Allocation.namedInput B td a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.wordRead_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.wordRead_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.wordPrepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.wordPrepare_bounds
