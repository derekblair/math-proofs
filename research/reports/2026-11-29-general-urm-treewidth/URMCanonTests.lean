import URMCanonRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
variable {α : Type}

/-- A complete OR chain, including the last OR against false. The
predicate circuits are all paid for, independent of their results. -/
def chain (p : α → Output Bool) : List α → Output Bool
  | [] => ⟨false,0⟩
  | i::xs =>
    let h := p i
    let t := chain p xs
    ⟨h.value || t.value,t.gates + (h.gates+1)⟩

theorem chain_iff (p : α → Output Bool) (xs : List α) :
    (chain p xs).value = true ↔ ∃ i ∈ xs, (p i).value = true := by
  induction xs with
  | nil => simp [chain]
  | cons i xs ih =>
    simp only [chain,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (h|⟨j,h,e⟩)
      · exact ⟨i,.inl rfl,h⟩
      · exact ⟨j,.inr h,e⟩
    · rintro ⟨j,rfl|h,e⟩
      · exact .inl e
      · exact .inr ⟨j,h,e⟩

theorem chain_gates (p : α → Output Bool) (xs : List α) (c : ℕ)
    (h : ∀ i, (p i).gates = c) : (chain p xs).gates = xs.length*(c+1) := by
  induction xs with
  | nil => simp [chain]
  | cons i xs ih => simp only [chain,ih,h,List.length_cons,Nat.succ_mul]

variable [Fintype α]

def existsBit (ord : LinearOrder α) (p : α → Output Bool) :=
  letI := ord
  chain p (Finset.univ.sort (· ≤ ·))

theorem existsBit_iff (ord : LinearOrder α) (p : α → Output Bool) :
    (existsBit ord p).value = true ↔ ∃ i, (p i).value = true := by
  letI := ord
  simp [existsBit,chain_iff]

theorem existsBit_gates (ord : LinearOrder α) (p : α → Output Bool) (c : ℕ)
    (h : ∀ i, (p i).gates = c) :
    (existsBit ord p).gates = Fintype.card α * (c+1) := by
  letI := ord
  have cost (xs : List α) := chain_gates p xs c h
  simp [existsBit,cost]

def checkField (ord : LinearOrder α) (x y : α → Bool) : Output Bool :=
  let z := existsBit ord fun i => ⟨Bool.xor (x i) (y i),1⟩
  ⟨Bool.xor z.value true,z.gates+1⟩

theorem checkField_iff (ord : LinearOrder α) (x y : α → Bool) :
    (checkField ord x y).value = true ↔ ∀ i, x i = y i := by
  have flip (a : Bool) : Bool.xor a true = true ↔ ¬ a = true := by cases a <;> decide
  have diff (a b : Bool) : ¬ Bool.xor a b = true ↔ a = b := by cases a <;> cases b <;> decide
  simp only [checkField,flip,existsBit_iff,not_exists,diff]

theorem checkField_gates (ord : LinearOrder α) (x y : α → Bool) :
    (checkField ord x y).gates = Fintype.card α * 2 + 1 := by
  let p := fun i => (⟨Bool.xor (x i) (y i),1⟩ : Output Bool)
  exact congrArg (fun z => z+1) (existsBit_gates ord p 1 (fun _ => rfl))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.chain_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.chain_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.existsBit_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.existsBit_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.checkField_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.checkField_gates
