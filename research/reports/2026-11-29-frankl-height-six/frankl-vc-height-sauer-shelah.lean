import Mathlib
open Finset
namespace FranklVC

variable {α : Type*} [DecidableEq α]

/-- Lift a shattered Boolean lattice monotonically into its union-closed family. -/
theorem lifts_shattered {F : Finset (Finset α)} {s : Finset α}
    (huc : ∀ ⦃a b⦄, a ∈ F → b ∈ F → a ∪ b ∈ F)
    (hs : F.Shatters s) :
    ∃ g : Finset α → Finset α,
      (∀ t ⊆ s, g t ∈ F ∧ s ∩ g t = t) ∧ Monotone g := by
  classical
  obtain ⟨e, he, hie⟩ := hs (empty_subset s)
  have hh (x : α) : ∃ r : Finset α, x ∈ s → r ∈ F ∧ s ∩ r = {x} := by
    by_cases h : x ∈ s
    · obtain ⟨r, hr, hir⟩ := hs (singleton_subset_iff.mpr h)
      exact ⟨r, fun _ => ⟨hr, hir⟩⟩
    · exact ⟨∅, fun hd => False.elim (h hd)⟩
  choose r hr using hh
  let g (t : Finset α) := e ∪ t.biUnion r
  have wipe (t : Finset α) : t ⊆ s → g t ∈ F ∧ s ∩ g t = t := by
    induction t using Finset.induction_on with
    | empty => simpa [g] using And.intro he hie
    | @insert x t hxt ih =>
      intro hsub
      have hx : x ∈ s := hsub (mem_insert_self _ _)
      have ht : t ⊆ s := subset_trans (subset_insert _ _) hsub
      have hg : g (insert x t) = r x ∪ g t := by
        simp only [g, biUnion_insert]
        ac_rfl
      rw [hg]
      obtain ⟨htF, htrace⟩ := ih ht
      exact ⟨huc (hr x hx).1 htF, by
        rw [inter_union_distrib_left, (hr x hx).2, htrace, singleton_union]⟩
  refine ⟨g, wipe, ?_⟩
  intro a b hab
  change e ∪ a.biUnion r ⊆ e ∪ b.biUnion r
  exact union_subset_union (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ hab)

theorem shattered_chain {F : Finset (Finset α)} {s : Finset α}
    (huc : ∀ ⦃a b⦄, a ∈ F → b ∈ F → a ∪ b ∈ F)
    (hs : F.Shatters s) :
    ∃ z : Fin (s.card+1) → Finset α, StrictMono z ∧ ∀ i, z i ∈ F := by
  classical
  obtain ⟨g, hg, hgmono⟩ := lifts_shattered huc hs
  let e : {x // x ∈ s} ≃ Fin s.card :=
    (Fintype.equivFin {x // x ∈ s}).trans (finCongr (by simp))
  let init (i : Fin (s.card+1)) : Finset α :=
    s.filter (fun x => if hx : x ∈ s then (e ⟨x,hx⟩).val < i.val else False)
  have sub (i) : init i ⊆ s := filter_subset _ _
  have trace (i x) (hx : x ∈ s) :
      x ∈ init i ↔ (e ⟨x,hx⟩).val < i.val := by
    simp [init, hx]
  refine ⟨g ∘ init, ?_, fun i => (hg _ (sub i)).1⟩
  intro i j hij
  change g (init i) < g (init j)
  have hij' : i.val < j.val := hij
  have hsub : init i ⊆ init j := by
    intro x hxi
    have hx := sub i hxi
    exact (trace j x hx).2 (lt_trans ((trace i x hx).1 hxi) hij')
  apply lt_of_le_of_ne (hgmono hsub)
  intro heq
  have hi : i.val < s.card := by
    have hj := j.isLt
    omega
  let xi := e.symm ⟨i.val,hi⟩
  have hr : (e xi).val = i.val := by simp [xi]
  have hjx : xi.val ∈ init j := (trace j _ xi.property).2 (by simpa [hr] using hij')
  have hix : xi.val ∉ init i := fun h => (lt_irrefl i.val) (by
    have hstrict := (trace i _ xi.property).1 h
    exact hr ▸ hstrict)
  apply hix
  rwa [show init i = init j by rw [← (hg _ (sub i)).2, heq, (hg _ (sub j)).2]]

theorem card_bound [Fintype α] (F : Finset (Finset α)) (h : ℕ)
    (huc : ∀ ⦃a b⦄, a ∈ F → b ∈ F → a ∪ b ∈ F)
    (height : ∀ (m : ℕ) (z : Fin m → Finset α),
      StrictMono z → (∀ i, z i ∈ F) → m ≤ h) :
    F.card ≤ ∑ i ∈ range h, (Fintype.card α).choose i := by
  simp_rw [← card_univ, ← card_powersetCard]
  refine (card_le_card_shatterer F).trans ((card_le_card ?_).trans card_biUnion_le)
  intro t ht
  have ht' : F.Shatters t := mem_shatterer.1 ht
  obtain ⟨z, hmono, hz⟩ := shattered_chain huc ht'
  have htcard : t.card + 1 ≤ h := height _ z hmono hz
  exact mem_biUnion.2 ⟨t.card, mem_range.2 (by omega), mem_powersetCard_univ.2 rfl⟩

end FranklVC
#print axioms FranklVC.lifts_shattered

#print axioms FranklVC.shattered_chain
#print axioms FranklVC.card_bound
