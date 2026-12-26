import URMCanonStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open Assembly URMTreewidth
variable {V : Type} [LinearOrder V] [Fintype V]

/-- Build the root key directly from the empty row and scan the
stored strings, with the off source as the default. -/
def finishRoot (t : ℕ) {n m : ℕ} (a : Batch (List Bool) V n m) : Output (Assembly.Product V n m) :=
  let k := writeKey (t+1) 0 0 ((rowField (t+1) 0 0).bits (initial (t+1)))
  let x := fetchBits k.value a.rows
  ⟨⟨⟨a.book.length,a.book.code,link n a.book.length x.value⟩,a.tests⟩,k.gates+x.gates⟩

theorem finishRoot_spec (t n : ℕ) (td : NiceTD V) :
    let f := fun _ : V => (0 : Fin (t+1))
    let s := Book.start (V := V) (n := n) (m := td.introEdges.card)
    finishRoot t (storedBatch (build td f s)) =
      ⟨prepare t n td,price (t+1) 0 0 + rootGates t n td⟩ := by
  simp only [finishRoot,writeKey_spec,storedBatch,fetchBits_spec,lookupRoot_spec,rootGates,prepare]

/-- The concrete last batch and the root read give exactly the old
machine and test counter. The second component charges just the root
read, since the last batch is already charged once in the node sum. -/
theorem prepare_bits (t n : ℕ) (td : NiceTD V) :
    let f := fun _ : V => (0 : Fin (t+1))
    let s := Book.start (V := V) (n := n) (m := td.introEdges.card)
    let tree := schedule (unrestricted V) td f
    let a := stepBits (frame td f s) tree
    a.gates = nodeCost td.introEdges.card tree + nodeGates td.introEdges.card tree ∧
      finishRoot t a.value = ⟨prepare t n td,price (t+1) 0 0 + rootGates t n td⟩ := by
  intro f s tree a
  have step : a = ⟨storedBatch (build td f s),
      nodeCost td.introEdges.card tree + nodeGates td.introEdges.card tree⟩ := frame_spec td f s
  rw [step]
  exact ⟨rfl,finishRoot_spec t n td⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.finishRoot_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.prepare_bits
