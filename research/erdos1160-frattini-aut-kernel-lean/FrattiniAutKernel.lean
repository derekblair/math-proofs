import FrattiniRank

namespace FrattiniAutKernel

variable {G Q : Type*} [Group G] [Group Q]

def quotientTrivial (q : G →* Q) : Subgroup (MulAut G) where
  carrier := {a | ∀ x, q (a x) = q x}
  one_mem' := by intro x; rfl
  mul_mem' := by
    intro a b ha hb x
    exact (ha (b x)).trans (hb x)
  inv_mem' := by
    intro a ha x
    have h := ha (a.symm x)
    rw [a.apply_symm_apply] at h
    exact h.symm

theorem kernel_card_dvd [Finite G] {A : Type*} [Finite A]
    (q : G →* Q) (hq : Function.Surjective q) (hk : q.ker ≤ frattini G)
    (gen : A → G) (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    Nat.card (quotientTrivial q) ∣ Nat.card q.ker ^ Nat.card A := by
  classical
  let H := quotientTrivial q
  let Y := {y : A → G // ∀ a, q (y a) = q (gen a)}
  let act (h : H) (y : Y) : Y :=
    ⟨fun a => h.val (y.val a), fun a => (h.property (y.val a)).trans (y.property a)⟩
  let _ : MulAction H Y :=
    { smul := act
      one_smul := by intro y; rfl
      mul_smul := by intro a b y; rfl }
  let _ : Finite Y := Finite.of_injective Subtype.val Subtype.val_injective
  let equiv : Y ≃ (A → q.ker) :=
    { toFun := fun y a => ⟨y.val a * (gen a)⁻¹, by
          apply MonoidHom.mem_ker.mpr
          rw [map_mul, map_inv, y.property, mul_inv_cancel]⟩
      invFun := fun k => ⟨fun a => (k a : G) * gen a, by
          intro a
          rw [map_mul, MonoidHom.mem_ker.mp (k a).property, one_mul]⟩
      left_inv := by
        intro y
        apply Subtype.ext
        funext a
        change (y.val a * (gen a)⁻¹) * gen a = y.val a
        group
      right_inv := by
        intro k
        funext a
        apply Subtype.ext
        change (k a : G) * gen a * (gen a)⁻¹ = (k a : G)
        group }
  have genY (y : Y) : Subgroup.closure (Set.range y.val) = ⊤ := by
    apply (CentralFrattini.generating_iff_of_frattini_kernel q hq hk y.val).mpr
    have he : q ∘ y.val = q ∘ gen := funext y.property
    rw [he]
    exact (CentralFrattini.generating_iff_of_frattini_kernel q hq hk gen).mp hgen
  have orb (y : Y) : Nat.card (MulAction.orbit H y) = Nat.card H := by
    let f : H → MulAction.orbit H y :=
      fun h => ⟨h • y, MulAction.mem_orbit_iff.mpr ⟨h, rfl⟩⟩
    have hbi : Function.Bijective f := by
      constructor
      · intro a b he
        apply Subtype.ext
        have hh : a.val.toMonoidHom = b.val.toMonoidHom := by
          apply MonoidHom.eq_of_eqOn_dense (genY y)
          rintro _ ⟨j,rfl⟩
          exact congrArg (fun v => v.val.val j) he
        exact MulEquiv.ext fun x => DFunLike.congr_fun hh x
      · rintro ⟨z,hz⟩
        obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp hz
        exact ⟨a, Subtype.ext ha⟩
    exact Nat.card_congr (Equiv.ofBijective f hbi).symm
  let O := MulAction.orbitRel.Quotient H Y
  let _ : Fintype O := Fintype.ofFinite O
  have hy : Nat.card Y = ∑ _ : O, Nat.card H := by
    rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits H Y), Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro a _
    exact orb a.out
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hy
  rw [← Nat.card_fun, ← Nat.card_congr equiv, hy]
  exact dvd_mul_left _ _

/-- The canonical automorphism action on the characteristic Frattini quotient. -/
def frattiniAction : MulAut G →* MulAut (G ⧸ frattini G) where
  toFun a := QuotientGroup.congr (frattini G) (frattini G) a (Subgroup.characteristic_iff_map_eq.mp inferInstance a)
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) x
    rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) x
    rfl

theorem frattiniAction_ker :
    (frattiniAction (G := G)).ker = quotientTrivial (QuotientGroup.mk' (frattini G)) := by
  ext a
  constructor
  · intro ha g
    have h := MonoidHom.mem_ker.mp ha
    exact congrArg (fun x : MulAut (G ⧸ frattini G) => x (QuotientGroup.mk' (frattini G) g)) h
  · intro ha
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) x
    exact ha g

theorem frattini_kernel_dvd [Finite G] {p : ℕ} [pp : Fact p.Prime]
    (hp : IsPGroup p G) :
    ∃ s h : ℕ, Nat.card G = p^h ∧ Nat.card (G ⧸ frattini G) = p^s ∧
      Nat.card (frattiniAction (G := G)).ker ∣ p^(s*(h-s)) ∧
      IsPGroup p (frattiniAction (G := G)).ker := by
  obtain ⟨s,hs,⟨gen,hgen⟩,_⟩ := FrattiniRank.frattini_rank_card hp
  obtain ⟨h,hh⟩ := hp.exists_card_eq
  let H := frattini G
  have hH : IsPGroup p H := hp.of_injective H.subtype Subtype.val_injective
  obtain ⟨a,ha⟩ := hH.exists_card_eq
  have hmul := H.card_mul_index
  rw [Subgroup.index_eq_card, ha, hs, hh, ← pow_add] at hmul
  have hsum : a+s = h := Nat.pow_right_injective pp.out.two_le hmul
  have hker : Nat.card H = p^(h-s) := by
    rw [ha, show h-s = a by omega]
  let q := QuotientGroup.mk' H
  have hqk : q.ker ≤ frattini G := (QuotientGroup.ker_mk' H).le
  have hd := kernel_card_dvd q (QuotientGroup.mk'_surjective H) hqk gen hgen
  rw [QuotientGroup.ker_mk', hker, Nat.card_fin, ← pow_mul, mul_comm (h-s) s] at hd
  have hd' : Nat.card (frattiniAction (G := G)).ker ∣ p^(s*(h-s)) :=
    by rw [frattiniAction_ker]; exact hd
  exact ⟨s,h,hh,hs,hd',IsPGroup.of_card_dvd_pow hd'⟩

theorem automorphism_group_dvd [Finite G] {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p G) :
    ∃ s h : ℕ, Nat.card G = p^h ∧ Nat.card (G ⧸ frattini G) = p^s ∧
      Nat.card (MulAut G) ∣ p^(s*(h-s)) * Nat.card (MulAut (G ⧸ frattini G)) := by
  obtain ⟨s,h,hh,hs,hd,_⟩ := frattini_kernel_dvd hp
  let f := frattiniAction (G := G)
  refine ⟨s,h,hh,hs,?_⟩
  have hc := f.ker.card_mul_index
  rw [Subgroup.index_ker] at hc
  rw [← hc]
  exact Nat.mul_dvd_mul hd (Subgroup.card_dvd_of_le (le_top : f.range ≤ ⊤) |>.trans
    (by rw [Subgroup.card_top]))

end FrattiniAutKernel
