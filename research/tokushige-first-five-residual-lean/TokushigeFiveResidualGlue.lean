namespace TokushigeFiveResidual

theorem checked_all (k : Nat) (hk : k≤5) : checked k=true := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5

/-- Every four relative-label rows admit a common witness with fixed anchored
first histogram, in all residual dimensions up to sixteen. -/
theorem residual_exists (k : Nat) (hk : k ≤ 5) (d₂ d₃ d₄ d₅ : List Digit)
    (h₂ : d₂.length=3*k+1) (h₃ : d₃.length=3*k+1)
    (h₄ : d₄.length=3*k+1) (h₅ : d₅.length=3*k+1) :
    ∃ w ∈ allWords (3*k+1), hist w=(k+1,k,k) ∧
      bad k 2 (wordScores d₂ w).2=false ∧ bad k 3 (wordScores d₃ w).2=false ∧
      bad k 4 (wordScores d₄ w).2=false ∧ bad k 5 (wordScores d₅ w).2=false :=
  residual_exists_of_checked k hk (checked_all k hk) d₂ d₃ d₄ d₅ h₂ h₃ h₄ h₅

theorem bad_false_iff (k r : Nat) (t : Triple) :
    bad k r t=false ↔
      k+1-r≤t.1 ∧ t.1≤k+r ∧ k+1-r≤t.2.1 ∧ t.2.1≤k+r ∧ k+1-r≤t.2.2 ∧ t.2.2≤k+r := by
  simp only [bad,decide_eq_false_iff_not]
  omega

#print axioms checked_all
#print axioms residual_exists
#print axioms bad_false_iff
end TokushigeFiveResidual
