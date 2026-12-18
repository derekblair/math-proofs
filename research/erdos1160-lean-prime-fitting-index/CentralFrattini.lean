import Mathlib

namespace CentralFrattini

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [pp : Fact p.Prime]

/-- Any nontrivial normal subgroup of a finite p-group contains a central
subgroup of order p. -/
theorem central_prime_subgroup (hG : IsPGroup p G) (H : Subgroup G)
    [H.Normal] (hn : H ≠ ⊥) :
    ∃ C : Subgroup G, C ≤ H ∧ C ≤ Subgroup.center G ∧ Nat.card C = p := by
  have hH : IsPGroup p H := hG.of_injective H.subtype Subtype.val_injective
  have hdH : p ∣ Nat.card H := by
    rcases hH.card_eq_or_dvd with h | h
    · have hlt := H.one_lt_card_iff_ne_bot.mpr hn
      omega
    · exact h
  have hone : (1 : H) ∈ MulAction.fixedPoints (ConjAct G) H := by
    simp [MulAction.mem_fixedPoints]
  obtain ⟨b, hb, hne⟩ :=
    (hG.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point
      H hdH hone
  have hbz : (b : G) ∈ Subgroup.center G := by
    change (b : G) ∈ (Subgroup.center G : Set G)
    rw [← ConjAct.fixedPoints_eq_center]
    apply MulAction.mem_fixedPoints.mpr
    intro g
    exact congrArg Subtype.val (MulAction.mem_fixedPoints.mp hb g)
  let D := H ⊓ Subgroup.center G
  have hD : IsPGroup p D := hG.of_injective D.subtype Subtype.val_injective
  have hdD : p ∣ Nat.card D := by
    rcases hD.card_eq_or_dvd with h | h
    · have hnD : D ≠ ⊥ := by
        intro he
        have hm : (b : G) ∈ D := ⟨b.property, hbz⟩
        rw [he, Subgroup.mem_bot] at hm
        exact hne (Subtype.ext hm.symm)
      have hlt := D.one_lt_card_iff_ne_bot.mpr hnD
      omega
    · exact h
  obtain ⟨c, hc⟩ : ∃ c : D, orderOf c = p := exists_prime_orderOf_dvd_card' p hdD
  refine ⟨Subgroup.zpowers (c : G), Subgroup.zpowers_le.mpr c.property.1,
    Subgroup.zpowers_le.mpr c.property.2, ?_⟩
  rw [Nat.card_zpowers]
  exact (orderOf_injective D.subtype Subtype.val_injective c).trans hc

/-- For a quotient whose kernel lies in the Frattini subgroup, projected
generator lists generate if and only if the original lists generate. -/
theorem generating_iff_of_frattini_kernel
    {Q A : Type*} [Group Q] (q : G →* Q) (hs : Function.Surjective q)
    (hk : q.ker ≤ frattini G) (xs : A → G) :
    Subgroup.closure (Set.range xs) = ⊤ ↔
      Subgroup.closure (Set.range (q ∘ xs)) = ⊤ := by
  rw [Set.range_comp, ← MonoidHom.map_closure]
  constructor
  · intro h
    rw [h, Subgroup.map_top_of_surjective q hs]
  · intro h
    apply frattini_nongenerating
    have he : (Subgroup.closure (Set.range xs)) ⊔ q.ker = ⊤ := by
      rw [← Subgroup.comap_map_eq q, h, Subgroup.comap_top]
    exact top_unique (he ▸ sup_le_sup_left hk _)

/-- Generating lists of each exact length exist on one side iff on the other.
In particular the minimum generator rank is preserved. -/
theorem generating_size_iff
    {Q : Type*} [Group Q] (q : G →* Q) (hs : Function.Surjective q)
    (hk : q.ker ≤ frattini G) (d : ℕ) :
    (∃ xs : Fin d → G, Subgroup.closure (Set.range xs) = ⊤) ↔
    (∃ ys : Fin d → Q, Subgroup.closure (Set.range ys) = ⊤) := by
  constructor
  · rintro ⟨xs,hx⟩
    exact ⟨q ∘ xs, (generating_iff_of_frattini_kernel q hs hk xs).mp hx⟩
  · rintro ⟨ys,hy⟩
    classical
    choose xs hx using fun i => hs (ys i)
    refine ⟨xs, (generating_iff_of_frattini_kernel q hs hk xs).mpr ?_⟩
    have he : q ∘ xs = ys := funext hx
    rw [he,hy]

/-- The exact structural step for central-Frattini induction. -/
theorem central_frattini_step (hG : IsPGroup p G) (hn : frattini G ≠ ⊥) :
    ∃ (C : Subgroup G) (_hC : C.Normal),
      C ≤ frattini G ∧ C ≤ Subgroup.center G ∧ Nat.card C = p ∧
      p * Nat.card (G ⧸ C) = Nat.card G ∧
      ∀ d : ℕ, (∃ xs : Fin d → G, Subgroup.closure (Set.range xs) = ⊤) ↔
               (∃ ys : Fin d → G ⧸ C, Subgroup.closure (Set.range ys) = ⊤) := by
  obtain ⟨C,hC,hz,hp⟩ := central_prime_subgroup hG (frattini G) hn
  let _ : C.Normal := Subgroup.normal_of_le_center hz
  refine ⟨C,inferInstance,hC,hz,hp,?_,?_⟩
  · rw [← hp, ← Subgroup.index_eq_card]
    exact C.card_mul_index
  · intro d
    apply generating_size_iff (QuotientGroup.mk' C) (QuotientGroup.mk'_surjective C) _ d
    simpa only [QuotientGroup.ker_mk'] using hC

/-- The automorphisms inducing identity on a quotient inject into choices
of one kernel element per generator. -/
theorem automorphism_kernel_bound {Q A : Type*} [Group Q] [Finite A]
    (q : G →* Q) (gens : A → G)
    (hgen : Subgroup.closure (Set.range gens) = ⊤) :
    Nat.card { e : G ≃* G // ∀ g, q (e g) = q g } ≤
      Nat.card q.ker ^ Nat.card A := by
  let f : { e : G ≃* G // ∀ g, q (e g) = q g } → (A → q.ker) :=
    fun e a => ⟨e.val (gens a) * (gens a)⁻¹, by
      apply MonoidHom.mem_ker.mpr
      rw [map_mul, e.property, map_inv, mul_inv_cancel]⟩
  have hf : Function.Injective f := by
    intro e e' he
    apply Subtype.ext
    have hhom : e.val.toMonoidHom = e'.val.toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro _ ⟨a, rfl⟩
      have ha := congrArg (fun k => (k a : G)) he
      exact mul_right_cancel ha
    exact MulEquiv.ext fun x => DFunLike.congr_fun hhom x
  simpa only [Nat.card_fun] using Nat.card_le_card_of_injective f hf

/-- For a finite p-group with Frattini quotient order p^s and an s-element
generating list, the quotient-trivial automorphisms have size at most p^(s(h-s)). -/
theorem frattini_automorphism_kernel_bound (h s : ℕ)
    (hcard : Nat.card G = p^h) (hs : Nat.card (G ⧸ frattini G) = p^s)
    (gens : Fin s → G) (hgen : Subgroup.closure (Set.range gens) = ⊤) :
    Nat.card {e : G ≃* G //
      ∀ g, QuotientGroup.mk' (frattini G) (e g) = QuotientGroup.mk' (frattini G) g} ≤
      p^(s*(h-s)) := by
  let H := frattini G
  have hg : IsPGroup p G := IsPGroup.of_card hcard
  have hp : IsPGroup p H := hg.of_injective H.subtype Subtype.val_injective
  obtain ⟨a,ha⟩ := hp.exists_card_eq
  have hmul := H.card_mul_index
  rw [Subgroup.index_eq_card, ha, hs, hcard, ← pow_add] at hmul
  have hsum : a+s = h := Nat.pow_right_injective pp.out.two_le hmul
  have hker : Nat.card H = p^(h-s) := by
    rw [ha, show h-s = a by omega]
  have hb := automorphism_kernel_bound (QuotientGroup.mk' H) gens hgen
  rw [QuotientGroup.ker_mk', hker, Nat.card_fin, ← pow_mul, mul_comm (h-s) s] at hb
  exact hb

end CentralFrattini
