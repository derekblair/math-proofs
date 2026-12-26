import Mathlib

namespace OddHallSection

theorem section_of_coprime
    {E S : Type*} [Group E] [Group S]
    (q : E →* S) (hq : Function.Surjective q)
    (hc : (Nat.card q.ker).Coprime (Nat.card S)) :
    ∃ s : S →* E, ∀ x, q (s x) = x := by
  have hidx : q.ker.index = Nat.card S := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv
  obtain ⟨H, hH⟩ := Subgroup.exists_left_complement'_of_coprime
    (N := q.ker) (hidx.symm ▸ hc)
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  let s := H.subtype.comp (hH.QuotientMulEquiv.toMonoidHom.comp e.symm.toMonoidHom)
  refine ⟨s, ?_⟩
  intro x
  let a := hH.QuotientMulEquiv (e.symm x)
  have he : (QuotientGroup.mk' q.ker) (a : E) = e.symm x := by
    exact hH.quotientGroupMk_leftQuotientEquiv (e.symm x)
  have ee := congrArg e he
  rw [e.apply_symm_apply] at ee
  exact ee

theorem section_over_subgroup
    {Γ Q : Type*} [Group Γ] [Group Q]
    (q : Γ →* Q) (hq : Function.Surjective q) (S : Subgroup Q)
    (hc : (Nat.card q.ker).Coprime (Nat.card S)) :
    ∃ s : S →* Γ, ∀ x : S, q (s x) = (x : Q) := by
  let E := S.comap q
  let qr := (q.comp E.subtype).codRestrict S (fun x => x.property)
  have hqr : Function.Surjective qr := by
    intro x
    obtain ⟨g, hg⟩ := hq (x : Q)
    have heg : g ∈ E := by
      change q g ∈ S
      rw [hg]
      exact x.property
    exact ⟨⟨g, heg⟩, Subtype.ext hg⟩
  have heq : Nat.card qr.ker = Nat.card q.ker := by
    let e : qr.ker ≃ q.ker :=
      { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
        invFun := fun x => ⟨⟨x.val, by
          change q x.val ∈ S
          rw [MonoidHom.mem_ker.mp x.property]
          exact S.one_mem⟩, Subtype.ext x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr e
  obtain ⟨s, hs⟩ := section_of_coprime qr hqr (heq.symm ▸ hc)
  exact ⟨E.subtype.comp s, fun x => congrArg Subtype.val (hs x)⟩

theorem lift_section_words
    {G Γ Q A : Type*} [Group G] [Group Γ] [Group Q]
    (π : G →* Γ) (hπ : Function.Surjective π)
    (q : Γ →* Q) (hq : Function.Surjective q) (S : Subgroup Q)
    (hc : (Nat.card q.ker).Coprime (Nat.card S)) (gen : A → S) :
    ∃ lift : A → G,
      (∀ i, q (π (lift i)) = (gen i : Q)) ∧
      (∀ w : FreeGroup A, FreeGroup.lift gen w = 1 →
        FreeGroup.lift lift w ∈ π.ker) := by
  obtain ⟨s, hs⟩ := section_over_subgroup q hq S hc
  classical
  choose lift hl using fun i => hπ (s (gen i))
  have he : π.comp (FreeGroup.lift lift) = s.comp (FreeGroup.lift gen) := by
    apply FreeGroup.ext_hom
    intro a
    simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of] using hl a
  refine ⟨lift, fun i => ?_, fun w hw => ?_⟩
  · rw [hl, hs]
  · apply MonoidHom.mem_ker.mpr
    change (π.comp (FreeGroup.lift lift)) w = 1
    rw [he, MonoidHom.comp_apply, hw, map_one]

/-- Choose section-compatible lifts for selected generators and arbitrary
quotient lifts for the others in one common presentation. -/
theorem lift_mixed_generators
    {G Γ Q A B : Type*} [Group G] [Group Γ] [Group Q]
    (π : G →* Γ) (hπ : Function.Surjective π)
    (q : Γ →* Q) (hq : Function.Surjective q) (S : Subgroup Q)
    (hc : (Nat.card q.ker).Coprime (Nat.card S))
    (inS : A → S) (others : B → Q) :
    ∃ lift : A ⊕ B → G,
      (∀ i, q (π (lift i)) = Sum.elim (fun a => (inS a : Q)) others i) ∧
      (∀ w : FreeGroup A, FreeGroup.lift inS w = 1 →
        FreeGroup.lift lift (FreeGroup.map Sum.inl w) ∈ π.ker) := by
  obtain ⟨g, hg, hwords⟩ := lift_section_words π hπ q hq S hc inS
  classical
  choose l hl using fun b => (hq.comp hπ) (others b)
  let combined := Sum.elim g l
  have he : (FreeGroup.lift combined).comp (FreeGroup.map Sum.inl) =
      FreeGroup.lift g := by
    apply FreeGroup.ext_hom
    intro a
    simp [combined]
  refine ⟨combined, ?_, ?_⟩
  · intro i
    cases i with
    | inl a => exact hg a
    | inr b => exact hl b
  · intro w hw
    change ((FreeGroup.lift combined).comp (FreeGroup.map Sum.inl)) w ∈ π.ker
    rw [he]
    exact hwords w hw

end OddHallSection
