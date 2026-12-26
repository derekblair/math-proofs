import Mathlib

namespace OddSylowPlacement

variable {Q : Type*} [Group Q] [Finite Q] {p : ℕ} [hp : Fact p.Prime]

/-- A single Sylow subgroup contains the lower p-group, meets the middle
subgroup exactly there, and surjects onto the p-group quotient. -/
theorem sylow_placement (T W : Subgroup Q) [W.Normal] (hTW : T ≤ W)
    (hT : IsPGroup p T) (hindex : ¬ p ∣ T.relIndex W)
    (hquot : IsPGroup p (Q ⧸ W)) :
    ∃ S : Sylow p Q, T ≤ (S : Subgroup Q) ∧
      (S : Subgroup Q) ⊓ W = T ∧
      (S : Subgroup Q).map (QuotientGroup.mk' W) = ⊤ := by
  obtain ⟨S, hTS⟩ := hT.exists_le_sylow
  let U := (S : Subgroup Q) ⊓ W
  have hTU : T ≤ U := le_inf hTS hTW
  have hUW : U ≤ W := inf_le_right
  have hUS : U ≤ (S : Subgroup Q) := inf_le_left
  obtain ⟨n, hn⟩ := S.isPGroup'.exists_card_eq
  have hdW : T.relIndex U ∣ T.relIndex W :=
    ⟨U.relIndex W, T.relIndex_mul_relIndex U W hTU hUW |>.symm⟩
  have hdP : T.relIndex U ∣ p ^ n := by
    rw [← hn]
    exact (T.relIndex_dvd_card U).trans (Subgroup.card_dvd_of_le hUS)
  have he : U = T := le_antisymm
    (Subgroup.relIndex_eq_one.mp
      (Nat.eq_one_of_dvd_coprimes (hp.out.coprime_pow_of_not_dvd hindex) hdW hdP)) hTU
  let image := S.mapSurjective (QuotientGroup.mk'_surjective W)
  have hTop : IsPGroup p (⊤ : Subgroup (Q ⧸ W)) :=
    hquot.of_injective (⊤ : Subgroup (Q ⧸ W)).subtype Subtype.val_injective
  refine ⟨S, hTS, he, ?_⟩
  exact (image.is_maximal' hTop le_top).symm

/-- The common Sylow subgroup contains lifts of the cyclic generator and all
lower generators. Its lifted power and conjugations land in the lower group. -/
theorem choose_cyclic_lift (T W : Subgroup Q) [W.Normal] (hTW : T ≤ W)
    (hT : IsPGroup p T) (hindex : ¬ p ∣ T.relIndex W) (u : ℕ)
    (hcard : Nat.card (Q ⧸ W) = p^u) [IsCyclic (Q ⧸ W)] :
    ∃ (S : Sylow p Q) (g : Q),
      T ≤ (S : Subgroup Q) ∧ (S : Subgroup Q) ⊓ W = T ∧
      (S : Subgroup Q).map (QuotientGroup.mk' W) = ⊤ ∧
      g ∈ (S : Subgroup Q) ∧
      (∀ x : Q ⧸ W, x ∈ Subgroup.zpowers (QuotientGroup.mk' W g)) ∧
      g^(p^u) ∈ T ∧
      ∀ t ∈ T, g * t * g⁻¹ ∈ T := by
  obtain ⟨S, hTS, hmeet, hmaps⟩ :=
    sylow_placement T W hTW hT hindex (IsPGroup.of_card hcard)
  obtain ⟨y, hy⟩ := IsCyclic.exists_generator (α := Q ⧸ W)
  have hym : y ∈ (S : Subgroup Q).map (QuotientGroup.mk' W) := by simp [hmaps]
  obtain ⟨g, hgS, hg⟩ := Subgroup.mem_map.mp hym
  refine ⟨S, g, hTS, hmeet, hmaps, hgS, ?_, ?_, ?_⟩
  · simpa only [hg] using hy
  · have hord : orderOf y = p^u := (orderOf_eq_card_of_forall_mem_zpowers hy).trans hcard
    have hW : g^(p^u) ∈ W := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' W (g^(p^u)) = 1
      rw [map_pow, hg, ← hord, pow_orderOf_eq_one]
    rw [← hmeet]
    exact ⟨(S : Subgroup Q).pow_mem hgS _, hW⟩
  · intro t ht
    rw [← hmeet]
    exact ⟨(S : Subgroup Q).mul_mem ((S : Subgroup Q).mul_mem hgS (hTS ht))
        ((S : Subgroup Q).inv_mem hgS),
      (inferInstance : W.Normal).conj_mem t (hTW ht) g⟩

end OddSylowPlacement
