import URMForestNumbered

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest

/-- Give both ranks a constant low bit for the comparison. Only the
rank bits pass through the switch. A tie takes the first input. -/
def rankMinimum (d : ℕ) (p q : Bus d) : Output (Bus d) :=
  let c := wins d (Fin.cases false q) (Fin.cases false p)
  let z := selectBus d c.value p q
  ⟨z.value,c.gates + z.gates⟩

theorem rankMinimum_gates (d : ℕ) (p q : Bus d) :
    (rankMinimum d p q).gates = 6*(d+1) + 3*d := by
  simp only [rankMinimum,wins_gates,selectBus]

theorem rankMinimum_spec (d a b : ℕ) (ha : a < 2^d) (hb : b < 2^d) :
    (rankMinimum d (digits d a) (digits d b)).value = digits d (min a b) := by
  have cmp : (wins d (Fin.cases false (digits d b))
      (Fin.cases false (digits d a))).value = true ↔ a ≤ b := by
    change (wins d (word d (toLex (b,false))) (word d (toLex (a,false)))).value = true ↔ _
    rw [word_le (d := d) (toLex (a,false)) (toLex (b,false)) ha hb,Prod.Lex.le_iff']
    exact ⟨fun h => h.1,fun h => ⟨h,fun _ => le_rfl⟩⟩
  simp only [rankMinimum,selectBus_spec,cmp]
  by_cases h : a ≤ b
  · rw [if_pos h,min_eq_left h]
  · rw [if_neg h,min_eq_right (lt_of_not_ge h).le]

variable {b n m : ℕ} (s : Row b n m) (x y : Fin b) (take : Bool) (d : ℕ)

/-- Copy the old rank buses and append the minimum of the two slot
ranks. Every selection bit, including the new one, costs one XOR. -/
def edgeWords : Output (Fin (m+1) → Bus (d+1)) :=
  let z := rankMinimum d (digits d (vertexRank s x)) (digits d (vertexRank s y))
  let old : Fin m → Bus (d+1) := fun e =>
    Fin.cases (Bool.xor (s.2.2.2.1 e) true) (digits d (s.2.2.2.2 (.inr e)).val)
  ⟨Edge.appendOne old (Fin.cases (Bool.xor take true) z.value),z.gates + m + 1⟩

def edgeWordsPrice (m d : ℕ) := 6*(d+1) + 3*d + m + 1

theorem edgeWords_gates :
    (edgeWords s x y take d).gates = edgeWordsPrice m d := by
  simp only [edgeWords,rankMinimum_gates,edgeWordsPrice]

theorem edgeWords_spec (hx : vertexRank s x < 2^d) (hy : vertexRank s y < 2^d) :
    (edgeWords s x y take d).value = fun i => word d (Edge.scores s x y take i) := by
  have flip (a : Bool) : Bool.xor a true = (!a) := by cases a <;> rfl
  funext i
  simp only [edgeWords,rankMinimum_spec d (vertexRank s x) (vertexRank s y) hx hy,
    flip,Edge.scores,Edge.appendOne]
  cases (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m+1)).symm i <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rankMinimum_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.rankMinimum_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edgeWords_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.edgeWords_spec
