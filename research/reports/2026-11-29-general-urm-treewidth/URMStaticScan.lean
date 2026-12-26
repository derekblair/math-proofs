import URMStaticCode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
/-- Registers in reverse order of creation. The sequential evaluator
represents them by a stack and walks from the top on every access. -/
inductive Stack (n m : ℕ) : ℕ → Type where
  | nil : Stack n m 0
  | cons {k : ℕ} (x : Cell n m) (s : Stack n m k) : Stack n m (k+1)

structure Access (α : Type) where
  result : α
  visits : ℕ

variable {V : Type} {n m k : ℕ}

def contents : {k : ℕ} → Stack n m k → Store n m k
  | _, .nil => Fin.elim0
  | _, .cons x s => Fin.cases x (contents s)

def scan : {k : ℕ} → Stack n m k → Fin k → Access (Cell n m)
  | _, .nil, i => Fin.elim0 i
  | _, .cons x s, i => Fin.cases ⟨x,1⟩ (fun j =>
      let r := scan s j
      ⟨r.result,r.visits + 1⟩) i

theorem scan_spec (s : Stack n m k) (i : Fin k) :
    (scan s i).result = contents s i ∧ (scan s i).visits = i.val + 1 := by
  induction s with
  | nil => exact Fin.elim0 i
  | cons x s ih =>
    cases i using Fin.cases
    · simp [scan,contents]
    · rename_i j
      simp [scan,contents,(ih j).1,(ih j).2]

def operand (p : Ports V n) (s : Stack n m k) : Pin V n m k → Access (Cell n m)
  | .literal x => ⟨x,0⟩
  | .edge e r => ⟨⟨p.allowed e,⟨p.weight e,r⟩⟩,0⟩
  | .reg i => scan s i

theorem operand_spec (p : Ports V n) (s : Stack n m k) (x : Pin V n m k) :
    (operand p s x).result = sample p (contents s) x ∧ (operand p s x).visits ≤ k := by
  cases x with
  | literal => exact ⟨rfl,Nat.zero_le _⟩
  | edge => exact ⟨rfl,Nat.zero_le _⟩
  | reg i => exact ⟨(scan_spec s i).1,(scan_spec s i).2.le.trans i.isLt⟩

def step (p : Ports V n) (s : Stack n m k) : Op V n m k → Access (Output (Cell n m))
  | .skip e x => ⟨⟨⟨Bool.xor (p.required e) true,x⟩,1⟩,0⟩
  | .mul x y =>
    let a := operand p s x
    let b := operand p s y
    ⟨product a.result b.result,a.visits + b.visits⟩
  | .alt x y =>
    let a := operand p s x
    let b := operand p s y
    ⟨compete a.result b.result,a.visits + b.visits⟩

theorem step_spec (p : Ports V n) (s : Stack n m k) (op : Op V n m k) :
    (step p s op).result = issue p (contents s) op ∧ (step p s op).visits ≤ k+k := by
  cases op with
  | skip => exact ⟨rfl,Nat.zero_le _⟩
  | mul x y =>
    obtain ⟨hx,lx⟩ := operand_spec p s x
    obtain ⟨hy,ly⟩ := operand_spec p s y
    exact ⟨congrArg₂ product hx hy,Nat.add_le_add lx ly⟩
  | alt x y =>
    obtain ⟨hx,lx⟩ := operand_spec p s x
    obtain ⟨hy,ly⟩ := operand_spec p s y
    exact ⟨congrArg₂ compete hx hy,Nat.add_le_add lx ly⟩

def replay (p : Ports V n) : {k : ℕ} → Code V n m k → Access (Output (Stack n m k))
  | _, .empty => ⟨⟨.nil,0⟩,0⟩
  | _, .push prev op =>
    let r := replay p prev
    let z := step p r.result.value op
    ⟨⟨.cons z.result.value r.result.value,r.result.gates + z.result.gates⟩,
      r.visits + z.visits⟩

theorem replay_spec (p : Ports V n) (c : Code V n m k) :
    contents (replay p c).result.value = (execute p c).value ∧
    (replay p c).result.gates = (execute p c).gates ∧
    (replay p c).visits + k ≤ k*k := by
  induction c with
  | empty => exact ⟨rfl,rfl,le_rfl⟩
  | @push j prev op ih =>
    obtain ⟨mem,cost,reads⟩ := ih
    obtain ⟨eq,le⟩ := step_spec p (replay p prev).result.value op
    rw [mem] at eq
    refine ⟨?_,?_,?_⟩
    · simp only [replay,execute,contents,eq,mem]
    · simp only [replay,execute,eq,cost]
    · change (replay p prev).visits + (step p (replay p prev).result.value op).visits +
        (j+1) ≤ (j+1)*(j+1)
      rw [show (j+1)*(j+1) = j*j + j + j + 1 by ring]
      omega

def answer (p : Ports V n) (c : Code V n m k) (i : Pin V n m k) : Access (Output (Cell n m)) :=
  let r := replay p c
  let z := operand p r.result.value i
  ⟨⟨z.result,r.result.gates⟩,r.visits + z.visits⟩

/-- Even with two complete register scans at each instruction,
including the final output access costs at most k² cell visits. -/
theorem answer_spec (p : Ports V n) (c : Code V n m k) (i : Pin V n m k) :
    (answer p c i).result.value = sample p (execute p c).value i ∧
    (answer p c i).result.gates = (execute p c).gates ∧
    (answer p c i).visits ≤ k*k := by
  obtain ⟨mem,cost,reads⟩ := replay_spec p c
  obtain ⟨eq,le⟩ := operand_spec p (replay p c).result.value i
  rw [mem] at eq
  exact ⟨eq,cost,(Nat.add_le_add_left le _).trans reads⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.scan_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.operand_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.step_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.replay_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.answer_spec
