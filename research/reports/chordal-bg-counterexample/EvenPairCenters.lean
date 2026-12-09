import Mathlib
namespace EvenPairCenters
theorem two_incoming_four {I : Type} (R : I → I → Prop)
    (a b c d : I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ i j, i ≠ j → R i j ∨ R j i) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ R x z ∧ R y z := by
  rcases h a b hab with habR | hbaR
  · rcases h b c hbc with hbcR | hcbR
    · rcases h b d hbd with hbdR | hdbR
      · rcases h c d hcd with hcdR | hdcR
        · exact ⟨b,c,d,hbc,hbd,hcd,hbdR,hcdR⟩
        · exact ⟨b,d,c,hbd,hbc,Ne.symm hcd,hbcR,hdcR⟩
      · exact ⟨a,d,b,had,hab,Ne.symm hbd,habR,hdbR⟩
    · exact ⟨a,c,b,hac,hab,Ne.symm hbc,habR,hcbR⟩
  · rcases h a c hac with hacR | hcaR
    · rcases h a d had with hadR | hdaR
      · rcases h c d hcd with hcdR | hdcR
        · exact ⟨a,c,d,hac,had,hcd,hadR,hcdR⟩
        · exact ⟨a,d,c,had,hac,Ne.symm hcd,hacR,hdcR⟩
      · exact ⟨b,d,a,hbd,Ne.symm hab,Ne.symm had,hbaR,hdaR⟩
    · exact ⟨b,c,a,hbc,Ne.symm hab,Ne.symm hac,hbaR,hcaR⟩

theorem full_direction (f : Bool → Bool → Bool) :
    (∀ b, ∃ a, f a b = true) ∨ (∀ a, ∃ b, f a b = false) := by
  by_contra! h
  obtain ⟨b,hb⟩ := h.1
  obtain ⟨a,ha⟩ := h.2
  specialize hb a
  specialize ha b
  cases f a b <;> simp_all

#print axioms two_incoming_four
#print axioms full_direction
end EvenPairCenters
