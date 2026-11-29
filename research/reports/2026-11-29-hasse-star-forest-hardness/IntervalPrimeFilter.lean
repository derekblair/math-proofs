import Mathlib

open scoped BigOperators

namespace IntervalPrimeFilter

variable {p : ℕ} [Fact p.Prime]

/-- Reduction of a p-integral rational, represented by an explicit fraction
whose denominator is nonzero modulo p. No total rational cast is used. -/
def Reduces (p : ℕ) [Fact p.Prime] (q : ℚ) (z : ZMod p) : Prop :=
  ∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ q = (a : ℚ)/(b : ℚ) ∧ z = (a : ZMod p)/(b : ZMod p)

private theorem rationalDen {b : ℤ} (hb : (b : ZMod p) ≠ 0) : (b : ℚ) ≠ 0 := by
  have hi : b ≠ 0 := by intro h; subst b; exact hb (by simp)
  exact_mod_cast hi

theorem reducesUnique {q : ℚ} {x y : ZMod p}
    (hx : Reduces p q x) (hy : Reduces p q y) : x = y := by
  obtain ⟨a,b,hb,eqx,hx⟩ := hx
  obtain ⟨c,d,hd,eqy,hy⟩ := hy
  have hQ := eqx.symm.trans eqy
  have hQ' := (div_eq_div_iff (rationalDen hb) (rationalDen hd)).mp hQ
  have hI : a*d = c*b := by exact_mod_cast hQ'
  have hZ := congrArg (fun s : ℤ => (s : ZMod p)) hI
  simp only [Int.cast_mul] at hZ
  rw [hx,hy,div_eq_div_iff hb hd]
  exact hZ

theorem reducesInt (a : ℤ) : Reduces p (a : ℚ) (a : ZMod p) :=
  ⟨a,1,by simp,by simp,by simp⟩

theorem reducesAdd {q r : ℚ} {x y : ZMod p}
    (hx : Reduces p q x) (hy : Reduces p r y) : Reduces p (q+r) (x+y) := by
  obtain ⟨a,b,hb,eqx,hx⟩ := hx
  obtain ⟨c,d,hd,eqy,hy⟩ := hy
  refine ⟨a*d+c*b,b*d,by simpa using mul_ne_zero hb hd,?_,?_⟩
  · rw [eqx,eqy,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,
      div_add_div _ _ (rationalDen hb) (rationalDen hd)]
    ring
  · rw [hx,hy,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,div_add_div _ _ hb hd]
    ring

theorem reducesMul {q r : ℚ} {x y : ZMod p}
    (hx : Reduces p q x) (hy : Reduces p r y) : Reduces p (q*r) (x*y) := by
  obtain ⟨a,b,hb,eqx,hx⟩ := hx
  obtain ⟨c,d,hd,eqy,hy⟩ := hy
  refine ⟨a*c,b*d,by simpa using mul_ne_zero hb hd,?_,?_⟩
  · rw [eqx,eqy,Int.cast_mul,Int.cast_mul,div_mul_div_comm]
  · rw [hx,hy,Int.cast_mul,Int.cast_mul,div_mul_div_comm]

theorem reducesSum {I : Type*} (S : Finset I) (q : I → ℚ) (z : I → ZMod p)
    (h : ∀ i ∈ S, Reduces p (q i) (z i)) : Reduces p (∑ i ∈ S, q i) (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (reducesInt (p := p) 0)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact reducesAdd (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem reducesProd {I : Type*} (S : Finset I) (q : I → ℚ) (z : I → ZMod p)
    (h : ∀ i ∈ S, Reduces p (q i) (z i)) : Reduces p (∏ i ∈ S, q i) (∏ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (reducesInt (p := p) 1)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact reducesMul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def denominator (p t : ℕ) (δ : ℤ) : ℤ := (t : ℤ)*p+δ

theorem mismatchUnit {t : ℕ} {δ : ℤ} (hδ : δ.natAbs < p) (hn : δ ≠ 0) :
    (denominator p t δ : ZMod p) ≠ 0 := by
  have hp : ((p : ℤ) : ZMod p) = 0 := by simp
  simp only [denominator, Int.cast_add,Int.cast_mul,hp,mul_zero,zero_add]
  intro hz
  apply hn
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd δ p).mp hz
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hδ)

theorem hitUnit {t : ℕ} (ht : 0 < t) (hlt : t < p) :
    ((t : ℤ) : ZMod p) ≠ 0 := by
  rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
  exact fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd ht hd)

theorem normalizedFilter (t : ℕ) (δ : ℤ) (ht : 0 < t) (htp : t < p)
    (hδ : δ.natAbs < p) :
    Reduces p ((p : ℚ)/(denominator p t δ : ℤ))
      (if δ=0 then (t : ZMod p)⁻¹ else 0) := by
  by_cases h : δ=0
  · subst δ
    refine ⟨1,(t : ℤ),hitUnit ht htp,?_,?_⟩
    · have hpℚ : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have htℚ : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
      simp only [denominator, add_zero, Int.cast_mul, Int.cast_natCast,Int.cast_one]
      field_simp
    · simp
  · refine ⟨(p : ℤ),denominator p t δ,mismatchUnit hδ h,by simp,?_⟩
    simp [h]

/-- Filter all marked events in one term.  The marked indices are numbered
by positive integers below p; every load error has magnitude below p. -/
theorem normalizedProduct {I : Type*} (S : Finset I) (n : I → ℕ) (δ : I → ℤ)
    (hpos : ∀ i ∈ S, 0 < n i) (hlt : ∀ i ∈ S, n i < p)
    (hδ : ∀ i ∈ S, (δ i).natAbs < p) :
    Reduces p (∏ i ∈ S, (p : ℚ)/(denominator p (n i) (δ i) : ℤ))
      (if ∀ i ∈ S, δ i=0 then ∏ i ∈ S, (n i : ZMod p)⁻¹ else 0) := by
  classical
  have h := reducesProd S _ _ (fun i hi => normalizedFilter (n i) (δ i) (hpos i hi) (hlt i hi) (hδ i hi))
  by_cases he : ∀ i ∈ S, δ i=0
  · rw [ite_eq_left he]
    convert h using 1
    exact Finset.prod_congr rfl (fun i hi => by simp [he i hi])
  · rw [ite_eq_right he]
    have hz : (∏ i ∈ S, if δ i=0 then (n i : ZMod p)⁻¹ else 0) = 0 := by
      push Not at he
      obtain ⟨i,hi,hneq⟩ := he
      exact Finset.prod_eq_zero hi (by simp [hneq])
    rwa [hz] at h

theorem denominatorNonzero (t : ℕ) (δ : ℤ) (ht : 0 < t) (_htp : t < p)
    (hδ : δ.natAbs < p) : denominator p t δ ≠ 0 := by
  by_cases h : δ = 0
  · subst δ
    have hp : 0 < p := (Fact.out : p.Prime).pos
    simp only [denominator, add_zero]
    exact mul_ne_zero (by exact_mod_cast ht.ne') (by exact_mod_cast hp.ne')
  · intro hzero
    exact mismatchUnit (t := t) hδ h (by rw [hzero, Int.cast_zero])

theorem normalizedRange (K : ℕ) (δ : ℕ → ℤ) (hK : K < p)
    (hδ : ∀ i ∈ Finset.range K, (δ i).natAbs < p) :
    Reduces p (∏ i ∈ Finset.range K, (p : ℚ)/(denominator p (i+1) (δ i) : ℤ))
      (if ∀ i ∈ Finset.range K, δ i = 0 then (K.factorial : ZMod p)⁻¹ else 0) := by
  have h := normalizedProduct (p := p) (Finset.range K) (fun i => i+1) δ
    (fun i _ => Nat.succ_pos i) (fun i hi => by have := Finset.mem_range.mp hi; omega) hδ
  have hh : (∏ i ∈ Finset.range K, ((i+1 : ℕ) : ZMod p)⁻¹) = (K.factorial : ZMod p)⁻¹ := by
    rw [Finset.prod_inv_distrib, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  rwa [hh] at h

/-- Integer-weighted sum of all filtered terms; only exact-load terms
survive, with the common factorial unit. -/
theorem normalizedWeightedRange {A : Type*} (S : Finset A)
    (K : ℕ) (w : A → ℤ) (δ : A → ℕ → ℤ) (hK : K < p)
    (hδ : ∀ a ∈ S, ∀ i ∈ Finset.range K, (δ a i).natAbs < p) :
    Reduces p
      (∑ a ∈ S, (w a : ℚ) * ∏ i ∈ Finset.range K,
        (p : ℚ)/(denominator p (i+1) (δ a i) : ℤ))
      (∑ a ∈ S, if ∀ i ∈ Finset.range K, δ a i = 0
        then (w a : ZMod p)*(K.factorial : ZMod p)⁻¹ else 0) := by
  apply reducesSum
  intro a ha
  have hh := reducesMul (reducesInt (p := p) (w a)) (normalizedRange K (δ a) hK (hδ a ha))
  by_cases he : ∀ i ∈ Finset.range K, δ a i = 0
  · rw [ite_eq_left he] at hh ⊢; exact hh
  · rw [ite_eq_right he, mul_zero] at hh
    rwa [ite_eq_right he]

end IntervalPrimeFilter

#print axioms IntervalPrimeFilter.reducesUnique
#print axioms IntervalPrimeFilter.reducesSum
#print axioms IntervalPrimeFilter.normalizedFilter
#print axioms IntervalPrimeFilter.normalizedProduct

#print axioms IntervalPrimeFilter.normalizedWeightedRange
