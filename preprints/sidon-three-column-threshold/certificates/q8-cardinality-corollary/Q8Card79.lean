import Q8Final
namespace SidonClique
theorem exact_max_q8_79 :
  (∃ A : Finset ℕ, A.card=23 ∧ (∀ a∈A,a≤78) ∧ PhiFreeNat 8 A) ∧
  (∀ A : Finset ℕ, (∀ a∈A,a≤78) → PhiFreeNat 8 A → A.card≤23) := by
  have hm : 79∈q8Witness := by
    exact Finset.mem_image.mpr ⟨⟨23,by decide⟩,Finset.mem_univ _,by decide⟩
  refine ⟨⟨q8Witness.erase 79, ?_, ?_, ?_⟩,?_⟩
  · rw [Finset.card_erase_of_mem hm,q8Witness_card]
  · intro a ha
    have hb := q8Witness_bound a (Finset.mem_of_mem_erase ha)
    have hn := Finset.ne_of_mem_erase ha
    omega
  · intro a ha b hb c hc d hd h
    exact q8Witness_free a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd) h
  · intro A hb hf
    have h := exact_q8_24.2 A hb hf
    omega
end SidonClique
#print axioms SidonClique.exact_max_q8_79
