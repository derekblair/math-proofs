import URMForestFirstName

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset KeyBits.Canon
variable {m d : ℕ}

/-- In compression the larger occurrence identifier breaks ties. -/
def challenger (a : Bus m) (s : Fin m → Bus (d+1)) (i j : Fin m) : Output Bool :=
  let better := outranks (s i) (s j) (i < j)
  ⟨a j && better.value,better.gates+1⟩

def unbeaten (a : Bus m) (s : Fin m → Bus (d+1)) (i : Fin m) : Output Bool :=
  let bad := chain (challenger a s i) (indices m)
  ⟨a i && Bool.xor bad.value true,bad.gates+2⟩

def unbeatenPrice (m d : ℕ) := m*(6*(d+1)+3)+2

theorem unbeaten_gates (a : Bus m) (s : Fin m → Bus (d+1)) (i : Fin m) :
    (unbeaten a s i).gates = unbeatenPrice m d := by
  have cell (j : Fin m) : (challenger a s i j).gates = 6*(d+1)+1+1 := by
    simp only [challenger,outranks_gates]
  simp only [unbeaten,chain_gates (challenger a s i) (indices m) _ cell]
  rw [indices,List.length_ofFn,unbeatenPrice] <;> rfl

theorem unbeaten_iff (a : Bus m) (w : Fin m → Weight)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (i : Fin m) :
    (unbeaten a (fun j => word d (w j)) i).value = true ↔
      a i = true ∧ ∀ j, a j = true → w j ≤ w i ∧ (w j = w i → j ≤ i) := by
  have flip (b : Bool) : Bool.xor b true = true ↔ ¬ b = true := by cases b <;> decide
  have better (j : Fin m) :
      (challenger a (fun k => word d (w k)) i j).value = true ↔
        a j = true ∧ (w i < w j ∨ (w i = w j ∧ i < j)) := by
    simp only [challenger,Bool.and_eq_true,outranks_iff _ _ (hw i) (hw j)]
  simp only [unbeaten,Bool.and_eq_true,flip,chain_iff,index_mem,true_and,better]
  constructor
  · rintro ⟨hi,no⟩
    refine ⟨hi,fun j hj => ⟨?_,?_⟩⟩
    · exact le_of_not_gt (fun lt => no ⟨j,hj,Or.inl lt⟩)
    · exact fun eq => le_of_not_gt (fun lt => no ⟨j,hj,Or.inr ⟨eq.symm,lt⟩⟩)
  · rintro ⟨hi,best⟩
    refine ⟨hi,?_⟩
    rintro ⟨j,hj,higher⟩
    rcases higher with lt|⟨eq,lt⟩
    · exact (not_lt_of_ge (best j hj).1) lt
    · exact (not_lt_of_ge ((best j hj).2 eq.symm)) lt

def strongestName (a : Bus m) (s : Fin m → Bus (d+1)) : Output (Bool × Bus d) :=
  let h := unbeaten a s
  let i := firstName d (fun j => (h j).value)
  ⟨i.value,(∑ j, (h j).gates)+i.gates⟩

def strongestPrice (m d : ℕ) := m*unbeatenPrice m d + firstPrice m d

theorem strongestName_gates (a : Bus m) (s : Fin m → Bus (d+1)) :
    (strongestName a s).gates = strongestPrice m d := by
  simp only [strongestName,unbeaten_gates,firstName_gates,sum_const,card_univ,
    nsmul_eq_mul,Nat.cast_id,Fintype.card_fin,strongestPrice]

theorem strongestName_none (a : Bus m) (s : Fin m → Bus (d+1)) (h : ∀ i, ¬ a i = true) :
    (strongestName a s).value = nameCommand d (none : Option (Fin m)) := by
  refine firstName_none d (fun i => (unbeaten a s i).value) ?_
  intro i
  simp only [unbeaten,Bool.and_eq_true]
  exact fun hit => h i hit.1

/-- Exactly one survivor when the mask contains a maximum. Two
unbeaten occurrences must tie on both score and identifier. -/
theorem unbeaten_eq (a : Bus m) (w : Fin m → Weight)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (i : Fin m) (hi : a i = true)
    (best : ∀ j, a j = true → w j ≤ w i ∧ (w j = w i → j ≤ i)) (j : Fin m) :
    (unbeaten a (fun k => word d (w k)) j).value = true ↔ j = i := by
  rw [unbeaten_iff a w hw j]
  constructor
  · rintro ⟨live,top⟩
    have eq := le_antisymm (top i hi).1 (best j live).1
    exact le_antisymm ((best j live).2 eq.symm) ((top i hi).2 eq)
  · rintro rfl
    exact ⟨hi,best⟩

theorem strongestName_some (a : Bus m) (w : Fin m → Weight)
    (hw : ∀ i, (ofLex (w i)).1 < 2^d) (i : Fin m) (hi : a i = true)
    (best : ∀ j, a j = true → w j ≤ w i ∧ (w j = w i → j ≤ i)) :
    (strongestName a (fun j => word d (w j))).value = nameCommand d (some i) := by
  have unique := unbeaten_eq a w hw i hi best
  exact firstName_some d (fun j => (unbeaten a (fun k => word d (w k)) j).value)
    i ((unique i).mpr rfl) (fun j hj => le_of_eq ((unique j).mp hj).symm)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.unbeaten_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.unbeaten_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.strongestName_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.strongestName_none
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.unbeaten_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.strongestName_some
