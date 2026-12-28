import URMIndexLookup
import URMJobTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker KeyBits KeyBits.Canon
variable {b w h n m : ℕ}

def query (t : ℕ) :=
  writeKey (t+1) 0 0 ((rowField (t+1) 0 0).bits (initial (t+1)))

theorem query_length (t : ℕ) : (query t).value.length ≤ keyWidth (t+1) := by
  rw [query,writeKey_spec]
  exact key_length _ (initial_good _)

/-- Locate the root on the released rows. The operand ports, clock
and program wires are the same as in the circuit interface. -/
def seal (t : ℕ) (a : Pool w h n m) : Output (Catalog w h n m) × ℕ :=
  let k := query t
  let x := lookup k.value a.rows
  let z := relocate a.buf.clock x.1.value
  (⟨⟨⟨a.buf.length,a.buf.code,z.value⟩,a.buf.tags⟩,
    (a.buf.gates+z.gates)+(k.gates+x.1.gates)⟩,x.2)

theorem seal_eq (t : ℕ) (a : Pool w h n m) :
    seal t a = (sealCatalog t a,rootCost (query t).value a.rows) := by
  simp only [seal,lookup_eq,sealCatalog,query]

theorem assembled_extent (data : Script b w n m) (s : Buffer w h n m) :
    extent (assemble data s).value.rows ≤ JobTape.treeWork data s := by
  cases data <;>
    simp only [assemble,chargeEarlier,JobTape.treeWork,binary_unpack,JobTape.gather_eq] <;>
    apply (node_extent _ _ _).trans <;> omega

theorem seal_le (t : ℕ) (data : Script (t+1) w n m) (s : Buffer w h n m) :
    (seal t (assemble data s).value).2 ≤ 11*keyWidth (t+1)+4+7*JobTape.treeWork data s := by
  rw [seal_eq]
  apply (root_le _ _).trans
  have hq := query_length t
  have he := assembled_extent data s
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.query_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.seal_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.assembled_extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.seal_le
