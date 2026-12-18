import MedianAllocation
import MedianIndexedGlue
import Mathlib.Data.Fintype.Card

namespace SumnerMedian

variable {I V : Type*} [DecidableEq V]

def IndexBudget (pool : I → Finset V) (need size : I → ℕ) (u : ℕ) : List I → Prop
  | [] => True
  | i::is => u + need i ≤ (pool i).card ∧ IndexBudget pool need size (u + size i) is

theorem allocateIndex
    (pool : I → Finset V) (need size : I → ℕ) (Good : I → Finset V → Prop)
    (fit : ∀ i q, q ⊆ pool i → need i ≤ q.card →
      ∃ chosen : Finset V, chosen ⊆ q ∧ chosen.card = size i ∧ Good i chosen)
    (is : List I) (nd : is.Nodup) (used : Finset V)
    (budget : IndexBudget pool need size used.card is) :
    ∃ chosen : I → Finset V,
      (∀ i ∈ is, chosen i ⊆ pool i \ used ∧ Good i (chosen i)) ∧
      (∀ i ∈ is, ∀ j ∈ is, i ≠ j → Disjoint (chosen i) (chosen j)) := by
  classical
  induction is generalizing used with
  | nil => exact ⟨fun _ => ∅, by simp, by simp⟩
  | cons i is ih =>
    obtain ⟨ni,nrest⟩ := List.nodup_cons.mp nd
    obtain ⟨hd,ht⟩ := budget
    obtain ⟨here,hin,hcard,hgood⟩ :=
      fit i (pool i \ used) Finset.sdiff_subset (available _ _ _ hd)
    have apart : Disjoint used here := by
      rw [Finset.disjoint_left]
      intro x hu hh
      exact (Finset.mem_sdiff.mp (hin hh)).2 hu
    have hc : (used ∪ here).card = used.card + size i := by
      rw [Finset.card_union_of_disjoint apart,hcard]
    obtain ⟨rest,hrest,hpair⟩ := ih nrest (used ∪ here) (by rwa [hc])
    let chosen := fun k => if k = i then here else rest k
    have thisHere : chosen i = here := if_pos rfl
    have thisRest : ∀ k ∈ is, chosen k = rest k := by
      intro k hk
      have hne : k ≠ i := by
        intro heq
        subst k
        exact ni hk
      exact if_neg hne
    have hsep : ∀ k ∈ is, Disjoint here (rest k) := by
      intro k hk
      rw [Finset.disjoint_left]
      intro x hh hx
      exact (Finset.mem_sdiff.mp ((hrest k hk).1 hx)).2 (Finset.mem_union_right _ hh)
    refine ⟨chosen, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · rw [thisHere]
        exact ⟨hin,hgood⟩
      · rw [thisRest k hk]
        refine ⟨?_,(hrest k hk).2⟩
        intro x hx
        obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp ((hrest k hk).1 hx)
        exact Finset.mem_sdiff.mpr ⟨hp,fun u => hn (Finset.mem_union_left _ u)⟩
    · intro k hk j hj hne
      rcases List.mem_cons.mp hk with hki | hkTail <;>
        rcases List.mem_cons.mp hj with hji | hjTail
      · subst k
        subst j
        exact (hne rfl).elim
      · subst k
        rw [thisHere,thisRest j hjTail]
        exact hsep j hjTail
      · subst j
        rw [thisHere,thisRest k hkTail]
        exact (hsep k hkTail).symm
      · rw [thisRest k hkTail, thisRest j hjTail]
        exact hpair k hkTail j hjTail hne

#print axioms allocateIndex
end SumnerMedian
