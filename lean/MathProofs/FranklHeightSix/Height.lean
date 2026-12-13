import MathProofs.FranklHeightSix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain

/-!
# Counting union-closed families of small height

* Placing a member `T` above every member of a subfamily lowers the height bound by one
  (`HeightLE.of_top`). A strictly increasing list of `m` such members lowers it by `m`
  (`HeightLE.of_tops`). So does a lift `A ↦ f A ⊇ A` out of the subfamily
  (`HeightLE.of_lift`).
* A union-closed family of height at most one has at most one member.
* A union-closed family of height at most two whose members all contain a set `K` has at most
  `|T \ K| + 1` members, `T` its top: each proper member misses a point of `T \ K`, and two
  proper members missing the same point would have a proper union, giving a chain of three
  (the dossier's `HeightTwoFiber.lean`, with the common points removed).
* In a union-closed family of height at most two, distinct members have union `T`. So the
  complements in `T` of the members are pairwise disjoint, and the total size is at least
  `(|Q| - 1)^2` (`sq_le_sum_card_of_heightLE_two`; `EXCLUDE-NEXT.md`, "Realized exceptional
  block").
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

/-- A member strictly above every member of a subfamily lowers the height bound by one. -/
theorem HeightLE.of_ssubset_top {P Q : Finset (Finset α)} {k : ℕ} {T : Finset α}
    (hP : HeightLE P (k + 1)) (hTQ : insert T Q ⊆ P) (hsub : ∀ A ∈ Q, A ⊂ T) :
    HeightLE Q k :=
  HeightLE.of_top hP ((subset_insert _ _).trans hTQ) (hTQ (mem_insert_self _ _))
    (fun h => (hsub T h).ne rfl) fun A hA => (hsub A hA).subset

/-- A strictly increasing list of members, all strictly above every member of a subfamily,
lowers the height bound by its length. -/
theorem HeightLE.of_tops {P : Finset (Finset α)} :
    ∀ (L : List (Finset α)) {Q : Finset (Finset α)} {k : ℕ}, HeightLE P (k + L.length) →
      (∀ B ∈ L, B ∈ P) → Q ⊆ P → (∀ A ∈ Q, ∀ B ∈ L, A ⊂ B) → L.Pairwise (· ⊂ ·) →
      HeightLE Q k
  | [], _, _, hP, _, hQP, _, _ => hP.mono hQP
  | B :: L, Q, k, hP, hLP, hQP, habove, hpw => by
    rw [List.pairwise_cons] at hpw
    have hB : B ∈ P := hLP B List.mem_cons_self
    have hQ' : HeightLE (insert B Q) (k + 1) := by
      refine HeightLE.of_tops L ?_ (fun B' hB' => hLP B' (List.mem_cons_of_mem _ hB'))
        (insert_subset hB hQP) ?_ hpw.2
      · rw [List.length_cons] at hP; rwa [show k + 1 + L.length = k + (L.length + 1) by omega]
      · intro A hA B' hB'
        rcases mem_insert.1 hA with rfl | hA
        · exact hpw.1 B' hB'
        · exact (habove A hA B List.mem_cons_self).trans (hpw.1 B' hB')
    exact HeightLE.of_ssubset_top hQ' subset_rfl fun A hA => habove A hA B List.mem_cons_self

/-- **Lifting.** If every member `A` of a subfamily `Q` has a lift `f A ⊇ A` in `P` outside `Q`,
then `Q` has height one less than `P`: the lift of the top of a chain of `Q` extends it. -/
theorem HeightLE.of_lift {P Q : Finset (Finset α)} {k : ℕ} (hP : HeightLE P (k + 1)) (hQP : Q ⊆ P)
    (f : Finset α → Finset α) (hf : ∀ A ∈ Q, f A ∈ P ∧ f A ∉ Q ∧ A ⊆ f A) : HeightLE Q k := by
  intro C hCQ hC
  by_contra hlt
  have hne : C.Nonempty := by rw [← card_pos]; omega
  obtain ⟨M, hM, hmax⟩ := exists_max_image C card hne
  -- the member of largest size contains every member of the chain
  have hsub : ∀ A ∈ C, A ⊆ M := by
    intro A hA
    by_cases hAM : A = M
    · rw [hAM]
    rcases hC (mem_coe.2 hA) (mem_coe.2 hM) hAM with h | h
    · exact h
    · rw [eq_of_subset_of_card_le h (hmax A hA)]
  obtain ⟨hfP, hfQ, hMf⟩ := hf M (hCQ hM)
  have hfC : f M ∉ C := fun h => hfQ (hCQ h)
  have := hP _ (insert_subset hfP (hCQ.trans hQP))
    (isChain_insert_top hC fun A hA => (hsub A hA).trans hMf)
  rw [card_insert_of_notMem hfC] at this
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
      Finset.ssubset_iff_subset_ne.2
        ⟨subset_ground hU, fun e => hzU (e ▸ (mem_sdiff.1 (hpick A hA').1).1)⟩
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

/-- In a union-closed family of height at most two, two distinct members have union the top:
otherwise one of them, their union and the top would form a chain of three. -/
theorem union_eq_ground_of_heightLE_two {Q : Finset (Finset α)} (hcl : UnionClosed Q)
    (hh : HeightLE Q 2) {A B : Finset α} (hA : A ∈ Q) (hB : B ∈ Q) (hAB : A ≠ B) :
    A ∪ B = ground Q := by
  have hU := hcl _ hA _ hB
  have hT := hcl.ground_mem ⟨A, hA⟩
  by_contra hne
  have hUT : A ∪ B ⊂ ground Q := Finset.ssubset_iff_subset_ne.2 ⟨subset_ground hU, hne⟩
  -- one of `A`, `B` is a proper subset of the union
  have hlow : ∃ C ∈ Q, C ⊂ A ∪ B := by
    by_cases hA' : A = A ∪ B
    · refine ⟨B, hB, Finset.ssubset_iff_subset_ne.2 ⟨subset_union_right, fun e => hAB ?_⟩⟩
      rw [hA', ← e]
    · exact ⟨A, hA, Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, hA'⟩⟩
  obtain ⟨C, hC, hCU⟩ := hlow
  have := HeightLE.of_tops [A ∪ B, ground Q] (Q := {C}) (k := 0) (by simpa using hh)
    (by intro D hD; simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
        rcases hD with rfl | rfl
        · exact hU
        · exact hT)
    (singleton_subset_iff.2 hC)
    (by intro D hD E hE; rw [mem_singleton.1 hD]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
        rcases hE with rfl | rfl
        · exact hCU
        · exact hCU.trans hUT)
    (by simp [hUT])
  have := this {C} subset_rfl (by simp)
  simp at this

/-- **Weight of a height-two family.** A union-closed family `Q` of height at most two has total
size at least `(|Q| - 1)^2`: the complements of its members in the top `T` are pairwise disjoint,
so the total size is at least `(|Q| - 1)|T|`, and `|T| ≥ |Q| - 1`. -/
theorem sq_le_sum_card_of_heightLE_two {Q : Finset (Finset α)} (hcl : UnionClosed Q)
    (hh : HeightLE Q 2) : (Q.card - 1) ^ 2 ≤ ∑ A ∈ Q, A.card := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  set T := ground Q with hTdef
  have hle : Q.card ≤ T.card + 1 := by
    simpa using card_le_of_heightLE_two hcl hh (K := ∅) fun A _ => empty_subset A
  -- the complements in `T` are pairwise disjoint
  have hdisj : (Q : Set (Finset α)).PairwiseDisjoint (fun A => T \ A) := by
    intro A hA B hB hAB
    rw [Function.onFun, disjoint_left]
    intro z hzA hzB
    have hU := union_eq_ground_of_heightLE_two hcl hh hA hB hAB
    have hzT : z ∈ A ∪ B := by rw [hU]; exact (mem_sdiff.1 hzA).1
    rcases mem_union.1 hzT with h | h
    · exact (mem_sdiff.1 hzA).2 h
    · exact (mem_sdiff.1 hzB).2 h
  have hcomp : ∑ A ∈ Q, (T \ A).card ≤ T.card := by
    rw [← card_biUnion hdisj]
    exact card_le_card fun z hz => by
      obtain ⟨A, -, hz⟩ := mem_biUnion.1 hz
      exact (mem_sdiff.1 hz).1
  have hsplit : ∑ A ∈ Q, (T \ A).card + ∑ A ∈ Q, A.card = Q.card * T.card := by
    rw [← sum_add_distrib]
    exact sum_const_nat fun A hA => card_sdiff_add_card_eq_card (subset_ground hA)
  have hmul : (Q.card - 1) * (Q.card - 1) ≤ (Q.card - 1) * T.card :=
    Nat.mul_le_mul_left _ (by omega)
  have hQT : (Q.card - 1) * T.card + T.card = Q.card * T.card := by
    have : 1 ≤ Q.card := card_pos.2 hne
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel this]
  rw [sq]
  omega

end FranklHeightSix
