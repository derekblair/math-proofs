namespace AgrawalIV1

theorem finiteMixedSlabs_none (L : ℕ) :
    ∀ x y, (x,y) ∈ finiteSlabPairs L [] → finiteMixedSlabOK x y := by
  simp [finiteSlabPairs]

theorem finiteMixedSlabs_cons {L N : ℕ} {Ns : List ℕ}
    (h₀ : finiteMixedSlabOK L N)
    (h₁ : ∀ x y, (x,y) ∈ finiteSlabPairs (N+1) Ns → finiteMixedSlabOK x y) :
    ∀ x y, (x,y) ∈ finiteSlabPairs L (N::Ns) → finiteMixedSlabOK x y := by
  intro x y h
  simp only [finiteSlabPairs,List.mem_cons] at h
  rcases h with h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact h₀
  · exact h₁ x y h

#print axioms finiteMixedSlabs_cons
end AgrawalIV1
