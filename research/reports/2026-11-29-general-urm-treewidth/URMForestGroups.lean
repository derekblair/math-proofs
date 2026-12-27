import URMForestJoin

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer KeyBits.Canon
variable {α : Type} {b w : ℕ}

def dropBatch (w n m : ℕ) (x : Fin b) (a : State b) :=
  let t := dropTrial a.2.2 x
  let xs := t.value.toList.map (rawFinish 0 (1 : Word m))
  (⟨fixedGroup w n 1 xs,t.gates,0,0⟩ : Tally (BranchGroup b (Actions w n m)))

def edgeBatch (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) :=
  let l := edgeTrial u.2.2 x y false
  let r := edgeTrial u.2.2 x y true
  let a := l.value.toList.map (rawFinish 0 (1 : Word m))
  let d := r.value.toList.map (rawFinish 0 (-(base m : Word m)))
  let g : BranchGroup b (Actions w n m) := ⟨(a ++ d).map Prod.fst,
    (a.map fun p => Seed.skip e (loadValue n p.2)) ++
    (d.map fun p => Seed.take e (loadValue n p.2)),2⟩
  (⟨g,l.gates+r.gates,0,0⟩ : Tally (BranchGroup b (Actions w n m)))

theorem dropBatch_eq (w n m : ℕ) (x : Fin b) (a : State b) :
    dropBatch w n m x a =
      ⟨dropGroup w n m x a,dropCost b (b+(a.1+1)) a.2.1,0,0⟩ := by
  simp only [dropBatch,dropTrial_eq,dropGroup,rawForget]

theorem edgeBatch_eq (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) :
    edgeBatch n m e x y u =
      ⟨edgeGroup n m e x y u,2*edgeCost b (b+(u.1+0)) u.2.1,0,0⟩ := by
  simp only [edgeBatch,edgeTrial_eq,edgeGroup,two_mul]

def visitLimit (b : ℕ) := CodeGen.codeLimit b + trialLimit b

/-- The same allowances apply to a single group, an entire child table
and a completed subtree. Code loop control counts one observation of
a phase flag, a stream marker or an admission bit. -/
def VisitBudget (b visits gates traffic control : ℕ) :=
  gates ≤ visits * visitLimit b ∧
    traffic ≤ visits * CodeGen.trafficLimit b ∧ control ≤ visits * 7

theorem VisitBudget.add {n m g h t u c d : ℕ}
    (left : VisitBudget b n g t c) (right : VisitBudget b m h u d) :
    VisitBudget b (n+m) (g+h) (t+u) (c+d) := by
  simp only [VisitBudget,add_mul] at left right ⊢
  exact ⟨Nat.add_le_add left.1 right.1,Nat.add_le_add left.2.1 right.2.1,
    Nat.add_le_add left.2.2 right.2.2⟩

def Within (z : Tally (BranchGroup b α)) :=
  VisitBudget b z.value.visits z.gates z.traffic z.control

theorem drop_bound (w n m : ℕ) (x : Fin b) (u : State b) (h : Good u) :
    Within (dropBatch w n m x u) := by
  have hn := h.2.1
  have hm := h.2.2.1
  simp only [Within,VisitBudget,dropBatch_eq,dropGroup,fixedGroup,one_mul]
  refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
  exact (dropCost_le (by omega) (by omega)).trans (Nat.le_add_left _ _)

theorem edge_bound (n m : ℕ) (e : Bus w) (x y : Fin b) (u : State b) (h : Good u) :
    Within (edgeBatch n m e x y u) := by
  have hn := h.2.1
  have hm := h.2.2.1
  simp only [Within,VisitBudget,edgeBatch_eq,edgeGroup]
  refine ⟨?_,Nat.zero_le _,Nat.zero_le _⟩
  exact Nat.mul_le_mul_left _ ((edgeCost_le (by omega) (by omega)).trans (Nat.le_add_left _ _))

theorem join_bound (w n m : ℕ) (u v : State b) (hu : Good u) (hv : Good v) :
    Within (joinBatch w n m u v) := by
  have a := hu.2.1
  have c := hu.2.2.1
  have d := hv.2.1
  have f := hv.2.2.1
  simp only [Within,VisitBudget,joinBatch_eq,joinGroup,fixedGroup,joinPrice]
  refine ⟨?_,CodeGen.join_traffic u.2.2 v.2.2 a c d f,CodeGen.join_control u.2.2 v.2.2⟩
  rw [visitLimit,mul_add]
  exact Nat.add_le_add (CodeGen.join_bound u.2.2 v.2.2 a c d f)
    (Nat.mul_le_mul (codes_le u.2.2 v.2.2) (joinCost_le (by omega) (by omega)))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.dropBatch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edgeBatch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.VisitBudget.add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.drop_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edge_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.join_bound
