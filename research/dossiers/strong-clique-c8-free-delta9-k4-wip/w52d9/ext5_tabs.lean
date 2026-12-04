theorem tab78 (qm : Nat) (hqm : qm < 1024) (hp : popc 10 qm = 7 ∨ popc 10 qm = 8) :
    ∃ σ, emb qm 4 cqK4E σ = true ∨ emb qm 4 cqK4 σ = true := by
  obtain ⟨σ, h⟩ := tab_all qm hqm
  have h1 : decide (popc 10 qm < 7) = false := decide_eq_false (by omega)
  have h2 : popc 10 qm ≤ 8 := by omega
  simp only [okAll, h1, Bool.false_or, if_pos h2, Bool.or_eq_true] at h
  exact ⟨σ, h⟩

theorem tab9 (qm : Nat) (hqm : qm < 1024) (hp : popc 10 qm = 9) : ∃ σ, emb qm 4 cqK4 σ = true := by
  obtain ⟨σ, h⟩ := tab_all qm hqm
  have h1 : decide (popc 10 qm < 7) = false := decide_eq_false (by omega)
  have h2 : ¬ popc 10 qm ≤ 8 := by omega
  simp only [okAll, h1, Bool.false_or, if_neg h2, if_pos hp] at h
  exact ⟨σ, h⟩

theorem tab10 (qm : Nat) (hqm : qm < 1024) (hp : popc 10 qm = 10) :
    emb qm 4 cqK4 [0, 1, 2, 3] = true ∧ emb qm 5 cqK5 [0, 1, 2, 3, 4] = true := by
  obtain ⟨σ, h⟩ := tab_all qm hqm
  have h1 : decide (popc 10 qm < 7) = false := decide_eq_false (by omega)
  have h2 : ¬ popc 10 qm ≤ 8 := by omega
  have h3 : ¬ popc 10 qm = 9 := by omega
  simp only [okAll, h1, Bool.false_or, if_neg h2, if_neg h3, Bool.and_eq_true] at h
  exact h
