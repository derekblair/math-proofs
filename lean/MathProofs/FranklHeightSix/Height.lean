import MathProofs.FranklHeightSix.Basic

/-!
# Counting union-closed families of small height

* Placing a member `T` above every member of a subfamily lowers the height bound by one
  (`HeightLE.of_top`).
* A union-closed family of height at most one has at most one member.
* A union-closed family of height at most two whose members all contain a set `K` has at most
  `|T \ K| + 1` members, `T` its top: each proper member misses a point of `T \ K`, and two
  proper members missing the same point would have a proper union, giving a chain of three
  (the dossier's `HeightTwoFiber.lean`, with the common points removed).
-/

namespace FranklHeightSix

open Finset

variable {α : Type*} [DecidableEq α]

/-- A member above every member of a subfamily, outside it, lowers the height bound by one. -/
theorem HeightLE.of_top {P Q : Finset (Finset α)} {k : ℕ} (hP : HeightLE P (k + 1))
    (hQP : Q ⊆ P) {T : Finset α} (hT : T ∈ P) (hTQ : T ∉ Q) (hsub : ∀ A ∈ Q, A ⊆ T) :
    HeightLE Q k := by
  intro C hCQ hC
  have hch := isChain_insert_top hC fun A hA => hsub A (hCQ hA)
  have := hP _ (insert_subset hT (hCQ.trans hQP)) hch
  rw [card_insert_of_notMem fun h => hTQ (hCQ h)] at this
  omega

/-- A union-closed family of height at most one has at most one member. -/
theorem card_le_one_of_heightLE_one {Q : Finset (Finset α)} (hcl : UnionClosed Q)
    (hh : HeightLE Q 1) : Q.card ≤ 1 := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  have hT := hcl.ground_mem hne
  refine card_le_one.2 fun A hA B hB => ?_
  have top : ∀ D ∈ Q, D = ground Q := by
    intro D hD
    by_contra hDT
    have hch := isChain_insert_top (C := {D}) (T := ground Q) (by simp)
      (fun A hA => by rw [mem_singleton.1 hA]; exact subset_ground hD)
    have := hh _ (insert_subset hT (singleton_subset_iff.2 hD)) hch
    rw [card_insert_of_notMem (by simpa using Ne.symm hDT), card_singleton] at this
    omega
  rw [top A hA, top B hB]

/-- A union-closed family of height at most two, all of whose members contain `K`, has at most
`|⋃ Q \ K| + 1` members. -/
theorem card_le_of_heightLE_two {Q : Finset (Finset α)} {K : Finset α} (hcl : UnionClosed Q)
    (hh : HeightLE Q 2) (hK : ∀ A ∈ Q, K ⊆ A) : Q.card ≤ (ground Q \ K).card + 1 := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  have hT := hcl.ground_mem hne
  have hmiss : ∀ A ∈ Q.erase (ground Q), ∃ z ∈ ground Q \ K, z ∉ A := by
    intro A hA
    obtain ⟨hne', hAQ⟩ := mem_erase.1 hA
    have hsub := subset_ground hAQ
    obtain ⟨z, hzT, hzA⟩ := not_subset.1 fun h => hne' (Subset.antisymm hsub h)
    exact ⟨z, mem_sdiff.2 ⟨hzT, fun hzK => hzA (hK A hAQ hzK)⟩, hzA⟩
  rcases (Q.erase (ground Q)).eq_empty_or_nonempty with he | ⟨A0, hA0⟩
  · have := card_erase_of_mem hT; rw [he, card_empty] at this; omega
  obtain ⟨z0, -, -⟩ := hmiss A0 hA0
  have : Nonempty α := ⟨z0⟩
  choose! pick hpick using hmiss
  have hinj : Set.InjOn pick (Q.erase (ground Q) : Set (Finset α)) := by
    intro A hA B hB hAB
    have hA' := mem_coe.1 hA
    have hB' := mem_coe.1 hB
    obtain ⟨_, hAQ⟩ := mem_erase.1 hA'
    obtain ⟨_, hBQ⟩ := mem_erase.1 hB'
    have hU := hcl _ hAQ _ hBQ
    have hzU : pick A ∉ A ∪ B := by
      rw [mem_union, not_or]; exact ⟨(hpick A hA').2, hAB ▸ (hpick B hB').2⟩
    have hUT : A ∪ B ⊂ ground Q :=
      Finset.ssubset_iff_subset_ne.2 ⟨subset_ground hU, fun e => hzU (e ▸ (mem_sdiff.1 (hpick A hA').1).1)⟩
    have key : ∀ C ∈ Q, C ⊆ A ∪ B → C = A ∪ B := by
      intro C hC hCU
      by_contra hne'
      have hch : IsChain (· ⊆ ·) (({C, A ∪ B, ground Q} : Finset (Finset α)) : Set (Finset α)) := by
        rw [coe_insert, coe_insert, coe_singleton]
        refine IsChain.insert (IsChain.pair hUT.1) fun D hD _ => ?_
        rcases hD with rfl | hD
        · exact Or.inl hCU
        · rw [Set.mem_singleton_iff.1 hD]; exact Or.inl (hCU.trans hUT.1)
      have hcard : ({C, A ∪ B, ground Q} : Finset (Finset α)).card = 3 := by
        rw [card_insert_of_notMem, card_pair hUT.ne]
        rw [mem_insert, mem_singleton, not_or]
        exact ⟨hne', fun e => not_subset_of_ssubset hUT (e ▸ hCU)⟩
      have := hh _ (by
        intro D hD; simp only [mem_insert, mem_singleton] at hD
        rcases hD with rfl | rfl | rfl
        · exact hC
        · exact hU
        · exact hT) hch
      omega
    exact (key A hAQ subset_union_left).trans (key B hBQ subset_union_right).symm
  have hmaps : Set.MapsTo pick (Q.erase (ground Q) : Set (Finset α)) (ground Q \ K : Finset α) :=
    fun A hA => (hpick A (mem_coe.1 hA)).1
  have := card_le_card_of_injOn pick hmaps hinj
  rw [card_erase_of_mem hT] at this
  omega

end FranklHeightSix
