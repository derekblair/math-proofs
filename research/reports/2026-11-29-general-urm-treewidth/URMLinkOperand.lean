import URMLinkCounter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open KeyBits Assembly Selector
variable {V : Type} {h w n m k : ℕ}

/-- The register field in a stored row is absolute. Conversion to
a displacement happens at each use, including the final output. -/
def relocate (clock : Bus h) (a : Operand w h n m) : Output (Operand w h n m) :=
  let d := distance clock a.reg
  let live := a.useReg && d.value.2
  let z := mask h live d.value.1
  ⟨⟨a.base,a.useEdge,a.edge,live,z.value⟩,d.gates+1+z.gates⟩

def unitCost (h : ℕ) := 7*h+1

theorem relocate_gates (clock : Bus h) (a : Operand w h n m) :
    (relocate clock a).gates = unitCost h := by
  simp only [relocate,distance_gates,mask,unitCost]
  omega

def inactive (w h n m : ℕ) : Operand w h n m :=
  ⟨⟨false,loadValue n (0,0)⟩,false,zero w,false,zero h⟩

def register (w n m : ℕ) (clock : Bus h) : Operand w h n m :=
  ⟨⟨false,⟨biased n 0,zero (width m)⟩⟩,false,zero w,true,clock⟩

def edgeArg (h : ℕ) (e : Bus w) (x : Wires n m) : Operand w h n m :=
  ⟨⟨false,x⟩,true,e,false,zero h⟩

/-- Specification of a stored source. An out-of-width name cannot
be valid in a fitting prefix. Never truncate it to a live name. -/
def absolute (h n : ℕ) (p : BitField (Sym2 V) w) : Source V m → Operand w h n m
  | .off => inactive w h n m
  | .fixed v => ⟨⟨true,loadValue n v⟩,false,zero w,false,zero h⟩
  | .take e c => edgeArg h (p.bits e) (loadValue n (0,c))
  | .reg i =>
    if i < 2^h then register w n m (digits h i) else inactive w h n m

theorem load_zero (n m : ℕ) :
    loadValue (m := m) n (0,0) = ⟨biased n 0,zero (width m)⟩ := by
  letI : NeZero (modulus m) := ⟨(pow_pos (positive m) (m+1)).ne'⟩
  have eq : encode m 0 = zero (width m) := by
    apply number_injective (width m)
    rw [encode,number_digits _ _ (word_bound m 0),number_zero,ZMod.val_zero]
  simp only [loadValue,eq]

theorem relocate_edge (clock : Bus h) (e : Bus w) (x : Wires n m) :
    (relocate clock (edgeArg h e x)).value = edgeArg h e x := by
  simp [relocate,edgeArg,mask,zero]

theorem relocate_spec (n : ℕ) (p : BitField (Sym2 V) w) (x : Source V m)
    (fit : k < 2^h) :
    (relocate (digits h k) (absolute h n p x)).value = Selector.operand h p (link n k x) := by
  cases x with
  | off => simp [absolute,relocate,inactive,mask,zero,link,Selector.operand]
  | fixed v => simp [absolute,relocate,mask,zero,link,Selector.operand]
  | take e c => rw [absolute,relocate_edge] <;> rfl
  | reg i =>
    by_cases lt : i < k
    · have small := lt.trans fit
      have eq := (distance_spec fit small).1 lt
      simp only [absolute,if_pos small,register,relocate,eq,link,dif_pos lt,Selector.operand]
      <;> simp [mask]
    · rw [link,dif_neg lt]
      by_cases small : i < 2^h
      · have eq := (distance_spec fit small).2 lt
        simp only [absolute,if_pos small,register,relocate,eq,Selector.operand,load_zero]
        <;> simp [mask,zero]
      · simp [absolute,small,inactive,relocate,Selector.operand,mask,zero]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.relocate_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.load_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.relocate_edge
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.relocate_spec
