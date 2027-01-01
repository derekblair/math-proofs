import URMAllocationTag

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
open URMTreewidth

structure Translation where
  bits : List Bool
  gates : ℕ
  probes : ℕ

variable {b d : ℕ}

/-- Walk from the root down. Joins give both children the same bank.
An edge reads both slots and retains the original two words in order. -/
def translate : NiceTD (Bus d) → Bank b d → Translation
  | .leaf, _ => ⟨[false,false],0,0⟩
  | .introV x c, r =>
    let i := seek (matchesWord r x)
    let u := storeWord r i.value (false,zero d)
    let y := translate c u.value
    let a := putSlot b i.value y.bits
    ⟨true::false::false::a.1,y.gates+(i.gates+u.gates),y.probes+a.2⟩
  | .forgetV x c, r =>
    let i := seek (unused r)
    let u := storeWord r i.value (true,x)
    let y := translate c u.value
    let a := putSlot b i.value y.bits
    ⟨true::false::true::a.1,y.gates+(i.gates+u.gates),y.probes+a.2⟩
  | .introE x z c, r =>
    let i := seek (matchesWord r x)
    let j := seek (matchesWord r z)
    let y := translate c r
    let a := putSlot b j.value (List.ofFn x ++ (List.ofFn z ++ y.bits))
    let p := putSlot b i.value a.1
    ⟨true::true::p.1,y.gates+(i.gates+j.gates),y.probes+(p.2+a.2)⟩
  | .join l c, r =>
    let y := translate l r
    let z := translate c r
    ⟨false::true::(y.bits ++ z.bits),y.gates+z.gates,y.probes+z.probes⟩

/-- Exact switch and comparison count, independent of the words and
the initial bank. The unary scan cost depends on the slot chosen. -/
def gateCount (b : ℕ) : NiceTD (Bus d) → ℕ
  | .leaf => 0
  | .introV _ c => gateCount b c + (findPrice b d + storePrice b d)
  | .forgetV _ c => gateCount b c + (freePrice b + storePrice b d)
  | .introE _ _ c => gateCount b c + (findPrice b d + findPrice b d)
  | .join l c => gateCount b l + gateCount b c

theorem translate_gates (c : NiceTD (Bus d)) (r : Bank b d) :
    (translate c r).gates = gateCount b c := by
  induction c generalizing r <;>
    simp_all only [translate,gateCount,find_gates,free_gates,store_gates]

def gateLimit (b d : ℕ) :=
  max (findPrice b d + findPrice b d) (findPrice b d + storePrice b d)

theorem gate_bound (b : ℕ) (c : NiceTD (Bus d)) :
    gateCount b c ≤ c.nodeCount * gateLimit b d := by
  have free : freePrice b ≤ findPrice b d := by
    unfold freePrice findPrice
    exact Nat.mul_le_mul_left _ (by omega)
  have two : findPrice b d + findPrice b d ≤ gateLimit b d := le_max_left _ _
  have one : findPrice b d + storePrice b d ≤ gateLimit b d := le_max_right _ _
  induction c <;> simp only [gateCount,NiceTD.nodeCount,add_mul,one_mul] <;> omega

theorem probe_bound (c : NiceTD (Bus d)) (r : Bank b d) :
    (translate c r).probes ≤ c.nodeCount * (b+b) := by
  induction c generalizing r with
  | leaf => exact Nat.zero_le _
  | introV x c ih =>
    rw [translate,NiceTD.nodeCount,add_mul,one_mul]
    exact Nat.add_le_add (ih _) ((put_bound _ _ _).trans (Nat.le_add_right _ _))
  | forgetV x c ih =>
    rw [translate,NiceTD.nodeCount,add_mul,one_mul]
    exact Nat.add_le_add (ih _) ((put_bound _ _ _).trans (Nat.le_add_right _ _))
  | introE x z c ih =>
    rw [translate,NiceTD.nodeCount,add_mul,one_mul]
    exact Nat.add_le_add (ih r) (Nat.add_le_add (put_bound _ _ _) (put_bound _ _ _))
  | join l c il ic =>
    rw [translate,NiceTD.nodeCount,add_mul,one_mul,add_mul]
    exact (Nat.add_le_add (il r) (ic r)).trans (Nat.le_add_right _ _)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.translate_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.gate_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.probe_bound
