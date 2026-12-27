import URMLinkOperand

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open KeyBits Assembly Selector

/-- Length indexes the output shape. Address arithmetic uses only
clock bits. The gate accumulator excludes key construction and tests. -/
structure Buffer (w h n m : ℕ) where
  length : ℕ
  code : Records w h n m length
  clock : Bus h
  tags : Fin length → Bus h
  gates : ℕ

variable {V : Type} {h w n m : ℕ}

/-- Fixed wiring at a write of shape j. The previously emitted words
are shared, with the old clock at the last position. -/
def extendTags {j : ℕ} (old : Fin j → Bus h) (clock : Bus h) (i : Fin (j+1)) : Bus h :=
  if hit : i.val < j then old ⟨i.val,hit⟩ else clock

theorem extend_indices (h j : ℕ) :
    extendTags (Selector.indices h j) (digits h j) = Selector.indices h (j+1) := by
  funext i
  by_cases lt : i.val < j
  · rw [extendTags,dif_pos lt] <;> rfl
  · have eq : i.val = j := by omega
    rw [extendTags,dif_neg lt]
    exact congrArg (digits h) eq.symm

def perWrite (h : ℕ) := 2 * unitCost h + 5*h

def snapshot (h : ℕ) (p : BitField (Sym2 V) w) (s : Book V n m) : Buffer w h n m :=
  ⟨s.length,records h p s.code,digits h s.length,Selector.indices h s.length,s.length * perWrite h⟩

def appendOp (s : Buffer w h n m) (skip alt : Bool) (x y : Operand w h n m) :
    Buffer w h n m × Operand w h n m :=
  let a := relocate s.clock x
  let b := relocate s.clock y
  let z := tick s.clock
  let op : Instruction w h n m := ⟨skip,alt,a.value,b.value⟩
  (⟨s.length+1,.push s.code op,z.value,extendTags s.tags s.clock,
      s.gates+(a.gates+b.gates+z.gates)⟩,
    register w n m s.clock)

theorem append_spec (p : BitField (Sym2 V) w) (s : Book V n m)
    (fit : s.length+1 < 2^h) (skip alt : Bool) (x y : Operand w h n m)
    (op : Op V n m s.length)
    (eq : (⟨skip,alt,(relocate (digits h s.length) x).value,
        (relocate (digits h s.length) y).value⟩ : Instruction w h n m) = instruction h p op) :
    appendOp (snapshot h p s) skip alt x y =
      (snapshot h p (s.write op),absolute h n p (m := m) (.reg s.length)) := by
  have small : s.length < 2^h := by omega
  have step : (s.length+1)*perWrite h = s.length*perWrite h + (unitCost h+unitCost h+5*h) := by
    rw [Nat.succ_mul]
    unfold perWrite
    rw [two_mul]
  simp only [appendOp,snapshot,Book.write,records,eq,relocate_gates,tick_gates,
    tick_value fit,extend_indices,step,absolute,if_pos small]

theorem append_skip (p : BitField (Sym2 V) w) (s : Book V n m)
    (fit : s.length+1 < 2^h) (e : Sym2 V) (c : Word m) :
    let x := edgeArg h (p.bits e) (loadValue n (0,c))
    appendOp (snapshot h p s) true false x x =
      (snapshot h p (s.write (.skip e (loadValue n (0,c)))),
        absolute h n p (m := m) (.reg s.length)) := by
  intro x
  apply append_spec p s fit
  unfold x
  simp only [relocate_edge] <;> rfl

theorem append_mul (p : BitField (Sym2 V) w) (s : Book V n m)
    (fit : s.length+1 < 2^h) (x y : Source V m) :
    appendOp (snapshot h p s) false false (absolute h n p x) (absolute h n p y) =
      (snapshot h p (s.write (.mul (link n s.length x) (link n s.length y))),
        absolute h n p (m := m) (.reg s.length)) := by
  apply append_spec p s fit
  have small : s.length < 2^h := by omega
  simp only [relocate_spec n p x small,relocate_spec n p y small,instruction]

theorem append_alt (p : BitField (Sym2 V) w) (s : Book V n m)
    (fit : s.length+1 < 2^h) (x y : Source V m) :
    appendOp (snapshot h p s) false true (absolute h n p x) (absolute h n p y) =
      (snapshot h p (s.write (.alt (link n s.length x) (link n s.length y))),
        absolute h n p (m := m) (.reg s.length)) := by
  apply append_spec p s fit
  have small : s.length < 2^h := by omega
  simp only [relocate_spec n p x small,relocate_spec n p y small,instruction]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.extend_indices
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.append_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.append_skip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.append_mul
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.append_alt
