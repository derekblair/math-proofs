import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace NineAbelian
open AddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- Scalar multiples of an element killed by 3 give an additive map out of ZMod 3. -/
def threeMap (a : G) (ha : 3 • a = 0) : ZMod 3 →+ G :=
  ZMod.lift 3 ⟨zmultiplesHom G a, by
    change (zmultiplesHom G a) ((3 : ℕ) : ℤ) = 0
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact ha⟩

private theorem threeMap_apply (a : G) (ha : 3 • a = 0) (u : ZMod 3) :
    threeMap a ha u = u.val • a := by
  calc
    threeMap a ha u = threeMap a ha ((u.val : ℤ) : ZMod 3) := by
      congr 1
      simp
    _ = _ := by
      unfold threeMap
      rw [ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]

private theorem twoNeg (b : G) (hb : 3 • b = 0) : 2 • b = -b := by
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul] using hb

private theorem elementary_of_exponent (hc : Nat.card G = 9) (hx : ∀ a : G, 3 • a = 0) :
    Nonempty (G ≃+ ZMod 3 × ZMod 3) := by
  classical
  letI : Finite G := Nat.finite_of_card_ne_zero (by omega)
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, hna⟩ := exists_ne (0 : G)
  have hao : addOrderOf a = 3 := by
    have h := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hx a))
    rcases h with h | h
    · have hh := addOrderOf_nsmul_eq_zero a
      rw [h, one_nsmul] at hh
      exact (hna hh).elim
    · exact h
  let K := zmultiples a
  have hk : K ≠ ⊤ := by
    intro top
    have card := (AddSubgroup.card_eq_iff_eq_top K).mpr top
    have ck : Nat.card K = 3 := by exact (Nat.card_zmultiples a).trans hao
    omega
  have hb : ∃ b : G, b ∉ K := by
    by_contra! nh
    exact hk (eq_top_iff.mpr (fun b _ => nh b))
  obtain ⟨b, hb⟩ := hb
  let f := (threeMap a (hx a)).coprod (threeMap b (hx b))
  have hf0 : ∀ u : ZMod 3 × ZMod 3, f u = 0 → u = 0 := by
    rintro ⟨u,v⟩ hz
    change threeMap a (hx a) u + threeMap b (hx b) v = 0 at hz
    rw [threeMap_apply, threeMap_apply] at hz
    have hnaK : a ∈ K := mem_zmultiples a
    have hvm : v.val • b ∈ K := by
      have h := K.neg_mem (K.nsmul_mem hnaK u.val)
      rw [← eq_neg_of_add_eq_zero_right hz] at h
      exact h
    have hv : v = 0 := by
      apply (ZMod.val_eq_zero v).mp
      have hvlt := ZMod.val_lt v
      have hcases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
      rcases hcases with h | h | h
      · exact h
      · rw [h, one_nsmul] at hvm
        exact (hb hvm).elim
      · rw [h, twoNeg _ (hx b)] at hvm
        exact (hb (by simpa using K.neg_mem hvm)).elim
    apply Prod.ext
    · change u = 0
      apply (ZMod.val_eq_zero u).mp
      have huv : u.val • a = 0 := by simpa [hv] using hz
      have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr huv
      rw [hao] at hdiv
      have hlt := ZMod.val_lt u
      exact Nat.eq_zero_of_dvd_of_lt hdiv hlt
    · exact hv
  have hfi : Function.Injective f := by
    intro x y he
    apply sub_eq_zero.mp
    apply hf0
    rw [map_sub, he, sub_self]
  have hfb : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨hfi, by
    rw [Nat.card_prod, Nat.card_zmod, hc]⟩
  exact ⟨(AddEquiv.ofBijective f hfb).symm⟩

/-- Finite abelian groups with nine elements, in atlas-ready form. -/
theorem card_nine_classification (hc : Nat.card G = 9) :
    Nonempty (G ≃+ ZMod 9) ∨ Nonempty (G ≃+ ZMod 3 × ZMod 3) := by
  classical
  by_cases hcyc : IsAddCyclic G
  · left
    exact ⟨(zmodAddCyclicAddEquiv hcyc).symm.trans
      (ZMod.ringEquivCongr hc).toAddEquiv⟩
  · right
    have exp : AddMonoid.exponent G = 3 :=
      (not_isAddCyclic_iff_exponent_eq_prime (by decide : Nat.Prime 3) (by simpa using hc)).mp hcyc
    apply elementary_of_exponent hc
    intro a
    have hh := AddMonoid.exponent_nsmul_eq_zero a
    rwa [exp] at hh

#print axioms card_nine_classification
end NineAbelian
