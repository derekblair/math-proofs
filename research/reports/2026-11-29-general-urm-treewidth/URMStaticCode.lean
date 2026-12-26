import URMStaticCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
/-- In a program with k preceding instructions every register operand
is an index strictly below k. Register zero is the newest result. -/
inductive Pin (V : Type) (n m k : ℕ) where
  | literal (x : Cell n m)
  | edge (e : Sym2 V) (r : Bus (width m))
  | reg (i : Fin k)

inductive Op (V : Type) (n m k : ℕ) where
  | skip (e : Sym2 V) (x : Wires n m)
  | mul (x y : Pin V n m k)
  | alt (x y : Pin V n m k)

inductive Code (V : Type) (n m : ℕ) : ℕ → Type where
  | empty : Code V n m 0
  | push {k : ℕ} (prev : Code V n m k) (op : Op V n m k) : Code V n m (k+1)

variable {V : Type} {n m k : ℕ}

abbrev Store (n m k : ℕ) := Fin k → Cell n m

def sample (p : Ports V n) (s : Store n m k) : Pin V n m k → Cell n m
  | .literal x => x
  | .edge e r => ⟨p.allowed e,⟨p.weight e,r⟩⟩
  | .reg i => s i

def shift : Pin V n m k → Pin V n m (k+1)
  | .literal x => .literal x
  | .edge e r => .edge e r
  | .reg i => .reg i.succ

theorem sample_shift (p : Ports V n) (s : Store n m k) (x : Cell n m) (i : Pin V n m k) :
    sample p (Fin.cases x s) (shift i) = sample p s i := by
  cases i <;> simp [sample,shift]

def issue (p : Ports V n) (s : Store n m k) : Op V n m k → Output (Cell n m)
  | .skip e x => ⟨⟨Bool.xor (p.required e) true,x⟩,1⟩
  | .mul x y => product (sample p s x) (sample p s y)
  | .alt x y => compete (sample p s x) (sample p s y)

/-- Tabulate each result once. No key, expression or branch list is
an operand of the instruction interpreter. -/
def execute (p : Ports V n) : {k : ℕ} → Code V n m k → Output (Store n m k)
  | _, .empty => ⟨Fin.elim0,0⟩
  | _, .push prev op =>
    let old := execute p prev
    let next := issue p old.value op
    ⟨Fin.cases next.value old.value,old.gates + next.gates⟩

def Stored (c : Code V n m k) (z : Term V m) :=
  ∃ i : Pin V n m k, ∀ p : Ports V n, sample p (execute p c).value i = run p z

theorem Stored.push {c : Code V n m k} {z : Term V m} (h : Stored c z) (op : Op V n m k) :
    Stored (.push c op) z := by
  obtain ⟨i,hi⟩ := h
  refine ⟨shift i,fun p => ?_⟩
  rw [execute]
  exact (sample_shift p _ _ i).trans (hi p)

/-- A concrete program witnesses the entire available set at once,
including every repeated use of the same subexpression. -/
def Realized (n j : ℕ) (S : Set (Term V m)) :=
  ∃ k, ∃ c : Code V n m k, k ≤ j ∧ (∀ p : Ports V n, (execute p c).gates = j) ∧
    ∀ z ∈ S, Stored c z

variable {j : ℕ} {S : Set (Term V m)}

theorem add_pin (c : Code V n m k) (size : k ≤ j)
    (price : ∀ p : Ports V n, (execute p c).gates = j)
    (old : ∀ z ∈ S, Stored c z) (z : Term V m) (new : Stored c z) :
    Realized n j (insert z S) := by
  refine ⟨k,c,size,price,?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl|h
  · exact new
  · exact old y h

theorem add_op (c : Code V n m k) (size : k ≤ j)
    (price : ∀ p : Ports V n, (execute p c).gates = j)
    (old : ∀ z ∈ S, Stored c z) (z : Term V m) (op : Op V n m k)
    (pos : 1 ≤ fee n z)
    (correct : ∀ p : Ports V n, (issue p (execute p c).value op).value = run p z)
    (gates : ∀ p : Ports V n, (issue p (execute p c).value op).gates = fee n z) :
    Realized n (j + fee n z) (insert z S) := by
  refine add_pin (.push c op) (Nat.add_le_add size pos) ?_
    (fun y hy => (old y hy).push op) z ?_
  · intro p
    simp only [execute,price,gates]
  · refine ⟨.reg 0,fun p => ?_⟩
    simp only [sample,execute,Fin.cases_zero,correct]

theorem lower (h : Built n j S) : Realized n j S := by
  induction h with
  | start => exact ⟨0,.empty,le_rfl,fun _ => rfl,by simp⟩
  | step _ z ok ih =>
    obtain ⟨k,c,size,price,old⟩ := ih
    cases z with
    | off =>
      exact add_pin c size price old .off ⟨.literal ⟨false,loadValue n (0,0)⟩,fun _ => rfl⟩
    | fixed v =>
      exact add_pin c size price old (.fixed v) ⟨.literal ⟨true,loadValue n v⟩,fun _ => rfl⟩
    | take e r =>
      exact add_pin c size price old (.take e r) ⟨.edge e (encode m r),fun _ => rfl⟩
    | skip e r =>
      exact add_op c size price old (.skip e r) (.skip e (loadValue n (0,r)))
        le_rfl (fun _ => rfl) (fun _ => rfl)
    | mul x y =>
      obtain ⟨i,hi⟩ := old x ok.1
      obtain ⟨u,hu⟩ := old y ok.2
      refine add_op c size price old (.mul x y) (.mul i u) ?_ ?_ ?_
      · simp [fee,priceP]
      · intro p; simp only [issue,hi,hu,run]
      · intro p; exact product_gates _ _
    | alt x y =>
      obtain ⟨i,hi⟩ := old x ok.1
      obtain ⟨u,hu⟩ := old y ok.2
      refine add_op c size price old (.alt x y) (.alt i u) ?_ ?_ ?_
      · simp [fee,priceA]
      · intro p; simp only [issue,hi,hu,run]
      · intro p; exact compete_gates _ _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.sample_shift
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Stored.push
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.add_pin
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.add_op
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.lower
