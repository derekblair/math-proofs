import Mathproofs.Combinatorics.Erdos552RichNeighbor

namespace Mathproofs.Erdos552TightPartnerDeletion

open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]
variable (G : Neighborhoods V)

/-- All neighbors in sufficiently large tight-partner fibers must occur
in the zero row of a full vertex with fewer than t zero entries. -/
theorem rich_incidence_light_subset (q t : ℕ) (u : V) (X : Finset V)
    (evenQ : Even q) (du : (G.N u).card = q+1) (light : (G.zeroRow u).card < t)
    (rich : ∀ x ∈ X, ∃ F : Finset V, t ≤ F.card ∧
      ∀ v ∈ F, (G.N v).card = q+1 ∧ G.zeroRow v = {x}) :
    G.N u ∩ X ⊆ G.zeroRow u := by
  intro x hx
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hx
  obtain ⟨F,nF,hF⟩ := rich x b
  rcases G.rich_neighbor_fiber_bound q u x F evenQ du a hF with yes | no
  · exact yes
  · omega

/-- One scaled inequality covers both the small zero rows and the full-degree
cap on large zero rows, without division or a floor convention for t. -/
theorem scaled_rich_incidence_at_full (q t : ℕ) (u : V) (X : Finset V)
    (evenQ : Even q) (du : (G.N u).card = q+1)
    (rich : ∀ x ∈ X, ∃ F : Finset V, t ≤ F.card ∧
      ∀ v ∈ F, (G.N v).card = q+1 ∧ G.zeroRow v = {x}) :
    t * (G.N u ∩ X).card ≤ (t+q+1) * (G.zeroRow u).card := by
  by_cases h : (G.zeroRow u).card < t
  · have c := Finset.card_le_card (G.rich_incidence_light_subset q t u X evenQ du h rich)
    exact (Nat.mul_le_mul_left t c).trans (Nat.mul_le_mul_right _ (by omega))
  · have cap : (G.N u ∩ X).card ≤ q+1 := by
      rw [← du]
      exact Finset.card_le_card (fun _ hx => (Finset.mem_inter.mp hx).1)
    calc
      _ ≤ t*(q+1) := Nat.mul_le_mul_left t cap
      _ = (q+1)*t := Nat.mul_comm _ _
      _ ≤ (q+1)*(G.zeroRow u).card := Nat.mul_le_mul_left _ (Nat.le_of_not_gt h)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Global rich-partner incidence bound over any chosen set of full vertices.
The right side uses only their total zero-row size. -/
theorem scaled_rich_incidence_sum (q t : ℕ) (W X : Finset V)
    (evenQ : Even q) (full : ∀ u ∈ W, (G.N u).card = q+1)
    (rich : ∀ x ∈ X, ∃ F : Finset V, t ≤ F.card ∧
      ∀ v ∈ F, (G.N v).card = q+1 ∧ G.zeroRow v = {x}) :
    t * (∑ u ∈ W, (G.N u ∩ X).card) ≤
      (t+q+1) * (∑ u ∈ W, (G.zeroRow u).card) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun u hu =>
    G.scaled_rich_incidence_at_full q t u X evenQ (full u hu) rich

#print axioms Mathproofs.Erdos552TightPartnerDeletion.rich_incidence_light_subset
#print axioms Mathproofs.Erdos552TightPartnerDeletion.scaled_rich_incidence_at_full
#print axioms Mathproofs.Erdos552TightPartnerDeletion.scaled_rich_incidence_sum

end Mathproofs.Erdos552TightPartnerDeletion
