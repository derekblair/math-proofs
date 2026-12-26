import CentralFrattini

namespace FrattiniRank

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [pp : Fact p.Prime]

theorem maximal_normal (hp : IsPGroup p G) (K : Subgroup G) (hK : IsCoatom K) :
    K.Normal := by
  have h : Group.IsNilpotent G ↔ (∀ H : Subgroup G, IsCoatom H → H.Normal) :=
    (Group.isNilpotent_of_finite_tfae (G := G)).out 1 3
  exact h.mp hp.isNilpotent K hK

theorem maximal_quotient_card (hp : IsPGroup p G) (K : Subgroup G)
    (hK : IsCoatom K) [K.Normal] : Nat.card (G ⧸ K) = p := by
  let q := QuotientGroup.mk' K
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective K
  have hq := hp.to_quotient K
  have hdiv : p ∣ Nat.card (G ⧸ K) := by
    rcases hq.card_eq_or_dvd with h | h
    · exact False.elim (hK.1 (Subgroup.index_eq_one.mp ((Subgroup.index_eq_card K).trans h)))
    · exact h
  obtain ⟨x,hx⟩ : ∃ x : G ⧸ K, orderOf x = p := exists_prime_orderOf_dvd_card' p hdiv
  let D := Subgroup.zpowers x
  have hDb : D ≠ ⊥ := by
    intro h
    have hd : Nat.card D = p := (Nat.card_zpowers x).trans hx
    rw [h, Subgroup.card_bot] at hd
    have := pp.out.one_lt
    omega
  have hk : K ≤ D.comap q := by
    intro y hy
    change q y ∈ D
    have he : q y = 1 := (QuotientGroup.eq_one_iff y).mpr hy
    rw [he]
    exact D.one_mem
  have hne : D.comap q ≠ K := by
    intro he
    have hbot : (⊥ : Subgroup (G ⧸ K)).comap q = K := QuotientGroup.ker_mk' K
    exact hDb (Subgroup.comap_injective hs (he.trans hbot.symm))
  have ht : D.comap q = ⊤ := hK.2 _ (lt_of_le_of_ne hk (Ne.symm hne))
  have hDt : D = ⊤ := by
    rw [← Subgroup.map_comap_eq_self_of_surjective hs D, ht,
      Subgroup.map_top_of_surjective q hs]
  calc
    Nat.card (G ⧸ K) = Nat.card D := by rw [hDt, Subgroup.card_top]
    _ = p := (Nat.card_zpowers x).trans hx

theorem frattini_pow_mem (hp : IsPGroup p G) (a : G) : a^p ∈ frattini G := by
  simp only [frattini, Order.radical, Subgroup.mem_iInf]
  intro K hK
  let _ : K.Normal := maximal_normal hp K hK
  let q := QuotientGroup.mk' K
  apply (QuotientGroup.eq_one_iff _).mp
  change q (a^p) = 1
  rw [map_pow]
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((maximal_quotient_card hp K hK) ▸ orderOf_dvd_natCard (q a))

theorem frattini_commutator_mem (hp : IsPGroup p G) (a b : G) : (a*b*a⁻¹*b⁻¹) ∈ frattini G := by
  simp only [frattini, Order.radical, Subgroup.mem_iInf]
  intro K hK
  let _ : K.Normal := maximal_normal hp K hK
  let _ : IsCyclic (G ⧸ K) := isCyclic_of_prime_card (maximal_quotient_card hp K hK)
  let _ : CommGroup (G ⧸ K) := IsCyclic.commGroup
  let q := QuotientGroup.mk' K
  apply (QuotientGroup.eq_one_iff _).mp
  change q ((a*b*a⁻¹*b⁻¹)) = 1
  simp [mul_assoc]

@[instance_reducible] def quotientCommGroup (hp : IsPGroup p G) : CommGroup (G ⧸ frattini G) :=
  CommGroup.mk (fun x y => by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) y
    have h : (QuotientGroup.mk' (frattini G)) (a*b*a⁻¹*b⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (frattini_commutator_mem hp a b)
    simp only [map_mul, map_inv] at h
    exact eq_of_mul_inv_eq_one (by simpa only [mul_inv_rev, mul_assoc] using h))

@[instance_reducible] def quotientZMod (hp : IsPGroup p G) :
    letI := quotientCommGroup hp
    Module (ZMod p) (Additive (G ⧸ frattini G)) := by
  letI := quotientCommGroup hp
  apply AddCommGroup.zmodModule
  intro x
  change x.toMul ^ p = (1 : G ⧸ frattini G)
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (frattini G) x.toMul
  rw [← ha, ← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (frattini_pow_mem hp a)

section Linear

variable {C : Type*} [CommGroup C] [Module (ZMod p) (Additive C)]

private theorem span_mul (S : Set C) :
    (AddSubgroup.toZModSubmodule p)
      (Subgroup.toAddSubgroup (Subgroup.closure S)) =
      Submodule.span (ZMod p) (Additive.toMul ⁻¹' S) := by
  rw [Subgroup.toAddSubgroup_closure]
  apply le_antisymm
  · change AddSubgroup.closure _ ≤ (Submodule.span (ZMod p) _).toAddSubgroup
    exact (AddSubgroup.closure_le _).mpr Submodule.subset_span
  · apply Submodule.span_le.mpr
    exact AddSubgroup.subset_closure

private theorem span_mul_top_iff (S : Set C) :
    Subgroup.closure S = ⊤ ↔
      Submodule.span (ZMod p) (Additive.toMul ⁻¹' S) = ⊤ := by
  rw [← span_mul, ← (AddSubgroup.toZModSubmodule p).map_top,
    (AddSubgroup.toZModSubmodule p).injective.eq_iff,
    ← (Subgroup.toAddSubgroup (G := C)).map_top,
    (Subgroup.toAddSubgroup (G := C)).injective.eq_iff]

end Linear

theorem frattini_rank_card (hp : IsPGroup p G) :
    ∃ s : ℕ, Nat.card (G ⧸ frattini G) = p^s ∧
      (∃ g : Fin s → G, Subgroup.closure (Set.range g) = ⊤) ∧
      (∀ d : ℕ, (∃ g : Fin d → G, Subgroup.closure (Set.range g) = ⊤) → s ≤ d) := by
  classical
  let C := G ⧸ frattini G
  let _ : CommGroup C := quotientCommGroup hp
  let M := Additive C
  let _ : Module (ZMod p) M := quotientZMod hp
  let _ : Finite C := inferInstanceAs (Finite (G ⧸ frattini G))
  let _ : Finite M := inferInstanceAs (Finite C)
  let _ : Module.Finite (ZMod p) M := Module.Finite.of_finite
  let s := Module.finrank (ZMod p) M
  let b := Module.finBasis (ZMod p) M
  let q := QuotientGroup.mk' (frattini G)
  have hq := QuotientGroup.mk'_surjective (frattini G)
  have hk : q.ker ≤ frattini G := by
    change (QuotientGroup.mk' (frattini G)).ker ≤ _
    rw [QuotientGroup.ker_mk']
  refine ⟨s, ?_, ?_, ?_⟩
  · change Nat.card M = p^s
    calc
      Nat.card M = Nat.card (Fin s → ZMod p) := Nat.card_congr b.equivFun.toEquiv
      _ = p^s := by rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  · apply (CentralFrattini.generating_size_iff q hq hk s).mpr
    refine ⟨fun a => (b a).toMul, (span_mul_top_iff (p := p) _).mpr ?_⟩
    have he : Additive.toMul ⁻¹' Set.range (fun a => (b a).toMul) = Set.range b := by
      ext x; simp
    rw [he]
    exact b.span_eq
  · intro d hd
    obtain ⟨ys,hy⟩ := (CentralFrattini.generating_size_iff q hq hk d).mp hd
    have hspan := (span_mul_top_iff (p := p) (Set.range ys)).mp hy
    let f : Fin d → M := fun a => Additive.ofMul (ys a)
    have he : Additive.toMul ⁻¹' Set.range ys = Set.range f := by
      ext x
      constructor
      · rintro ⟨j,hj⟩
        exact ⟨j, Additive.toMul.injective hj⟩
      · rintro ⟨j,hj⟩
        exact ⟨j, congrArg Additive.toMul hj⟩
    rw [he] at hspan
    have h := finrank_range_le_card (R := ZMod p) f
    change Module.finrank (ZMod p) (Submodule.span _ (Set.range f)) ≤ _ at h
    rw [hspan, finrank_top, Fintype.card_fin] at h
    exact h

end FrattiniRank
