import URMLinkTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open KeyBits KeyBits.Canon Assembly URMTreewidth

variable {V : Type} {w h n m : ℕ}

structure Catalog (w h n m : ℕ) where
  ops : Selector.Image w h n m
  tags : Fin ops.length → Bus h

def indexed (x : Selector.Image w h n m) : Catalog w h n m :=
  ⟨x,Selector.indices h x.length⟩

def linkCost (h r : ℕ) := r * perWrite h + unitCost h

theorem link_formula (h r : ℕ) :
    linkCost h r = (2*r+1)*(7*h+1) + r*(5*h) := by
  unfold linkCost perWrite unitCost
  ring

/-- Retrieve the terminal source by a bit scan. The final operand
uses the clock after all writes, even when there were no writes. -/
def sealCatalog (t : ℕ) (a : Pool w h n m) : Output (Catalog w h n m) :=
  let k := writeKey (t+1) 0 0 ((rowField (t+1) 0 0).bits (initial (t+1)))
  let x := findBits k.value a.rows
  let z := relocate a.buf.clock x.value
  ⟨⟨⟨a.buf.length,a.buf.code,z.value⟩,a.buf.tags⟩,(a.buf.gates+z.gates)+(k.gates+x.gates)⟩

theorem seal_spec (p : BitField (Sym2 V) w) (t : ℕ) (a : Batch (List Bool) V n m)
    (fit : a.book.length < 2^h) :
    let z := finishRoot t a
    sealCatalog t (pack h p a) =
      ⟨indexed (Selector.image h p z.value.machine),linkCost h a.book.length + z.gates⟩ := by
  let keyBits := (writeKey (t+1) 0 0 ((rowField (t+1) 0 0).bits (initial (t+1)))).value
  have linkEq := relocate_spec n p (fetchBits keyBits a.rows).value fit
  simp only [sealCatalog,pack,snapshot,find_spec,relocate_gates,finishRoot,indexed,Selector.image,linkCost]
  rw [linkEq]
  <;> rfl

def emptyBuffer (w h n m : ℕ) : Buffer w h n m :=
  ⟨0,.empty,digits h 0,Selector.indices h 0,0⟩

theorem start_eq (h n m : ℕ) (p : BitField (Sym2 V) w) :
    emptyBuffer w h n m =
      snapshot h p (Book.start (n := n) (m := m)) := by
  simp only [emptyBuffer,snapshot,Book.start,Selector.records,zero_mul]

def produce (t h : ℕ) (data : Script (t+1) w n m) : Output (Catalog w h n m) :=
  let a := assemble data (emptyBuffer w h n m)
  let z := sealCatalog t a.value
  ⟨z.value,z.gates+a.gates⟩

variable [LinearOrder V] [Fintype V]

theorem room_at_start (t n m : ℕ) (td : NiceTD V) :
    (Book.start (V := V) (n := n) (m := m)).length + td.nodeCount * writes (t+1) <
      2^Selector.addrWidth td.nodeCount (t+1) := by
  simp only [Book.start,zero_add]
  apply lt_of_le_of_lt _ (strict_capacity td.nodeCount (t+1))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (writes_power (t+1))

/-- No register words or selector instructions are supplied. The
compiler recovers every field of the reference image and accounts
for canonicalization, comparisons and register work just once. -/
theorem produce_spec (p : BitField (Sym2 V) w) (t n : ℕ) (td : NiceTD V) :
    let h := Selector.addrWidth td.nodeCount (t+1)
    let f := fun _ : V => (0 : Fin (t+1))
    let z := (prepare t n td).machine
    produce t h (script p n td.introEdges.card td f) =
      ⟨indexed (Selector.image h p z),linkCost h z.length + (keyBuild t td + keyGates t n td)⟩ := by
  intro h f z
  let s : Book V n td.introEdges.card := Book.start
  have room := room_at_start t n td.introEdges.card td
  have fit : (storedBatch (build td f s)).book.length < 2^h :=
    (build_spec td f s).size.trans_lt room
  have tree := assemble_spec p td f s (h := h) room
  have last := seal_spec p t (storedBatch (build td f s)) fit
  have root : finishRoot t (storedBatch (build td f s)) =
      ⟨prepare t n td,price (t+1) 0 0 + rootGates t n td⟩ := finishRoot_spec t n td
  rw [root] at last
  have len : (storedBatch (build td f s)).book.length = z.length := rfl
  rw [len] at last
  have start : emptyBuffer w h n td.introEdges.card = snapshot h p s :=
    start_eq h n td.introEdges.card p
  simp only [produce,start,tree,last,total_split]
  simp only [keyBuild,keyGates,instructions,f,z]
  <;> congr 1 <;> ac_rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.link_formula
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.seal_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.start_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.room_at_start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.produce_spec
