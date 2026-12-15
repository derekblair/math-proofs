import MathProofs.Erdos940.LocalLift
import MathProofs.Erdos940.FiniteFamily
import MathProofs.Erdos940.GaussSum

open scoped BigOperators
open Finset

namespace Erdos940

/-! ### Large-prime Hensel lifting and prime-power local lower bounds -/

/-- Auxiliary polynomial remainder for `(c + z) ^ (m + 1)`. -/
def shiftTail : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, c, z => (m + 1) * c ^ m + c * shiftTail m c z + z * shiftTail m c z

theorem shiftTail_formula (m c z : ℕ) :
    (c + z) ^ (m + 1) = c ^ (m + 1) + (m + 1) * c ^ m * z + z ^ 2 * shiftTail m c z := by
  induction m with
  | zero => simp [shiftTail]
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [shiftTail]
    ring

theorem shiftTail_stable (m c mod z₁ z₂ : ℕ) (h : z₁ ≡ z₂ [MOD mod]) :
    shiftTail m c z₁ ≡ shiftTail m c z₂ [MOD mod] := by
  induction m with
  | zero => exact Nat.ModEq.refl 0
  | succ m ih =>
    exact ((Nat.ModEq.refl _).add (ih.mul_left c)).add (h.mul ih)

/-- Primitive solutions modulo `p`: solutions with at least one active coordinate
nonzero modulo `p` (so the corresponding partial derivative is a unit mod `p`). -/
def primSolFinset (r : ℕ) (d : Fin r → ℕ) (a p : ℕ) : Finset (Fin r → Fin p) :=
  Finset.univ.filter fun x =>
    (∑ j, d j * (x j).val ^ r) ≡ a [MOD p] ∧ ∃ j : Fin r, ¬ p ∣ d j ∧ ¬ p ∣ (x j).val

def primSolCount (r : ℕ) (d : Fin r → ℕ) (a p : ℕ) : ℕ :=
  (primSolFinset r d a p).card

theorem primSolCount_eq_of_not_dvd {r a p : ℕ} (d : Fin r → ℕ) (hr : 1 ≤ r) (ha : ¬ p ∣ a) :
    primSolCount r d a p = solCount r d a p := by
  unfold primSolCount primSolFinset solCount
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
  intro hsol
  by_contra hno
  push Not at hno
  have hdvd_sum : p ∣ ∑ j : Fin r, d j * (x j).val ^ r := by
    refine Finset.dvd_sum fun j _ => ?_
    by_cases hdj : p ∣ d j
    · exact dvd_mul_of_dvd_left hdj _
    · exact dvd_mul_of_dvd_right (dvd_pow (hno j hdj) (by omega)) _
  have ha0 : a ≡ 0 [MOD p] := hsol.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd_sum)
  exact ha (Nat.modEq_zero_iff_dvd.mp ha0)

theorem solCount_le_primSolCount_add {r a p : ℕ} [Fact p.Prime] (d : Fin r → ℕ) :
    solCount r d a p ≤
      primSolCount r d a p +
        p ^ (r - (Finset.univ.filter fun j : Fin r => (d j : ZMod p) ≠ 0).card) := by
  classical
  have hp : p.Prime := Fact.out
  set S := Finset.univ.filter fun j : Fin r => (d j : ZMod p) ≠ 0
  set bad := (Finset.univ.filter fun x : Fin r → Fin p =>
    (∑ j, d j * (x j).val ^ r) ≡ a [MOD p]) \ primSolFinset r d a p
  have hsub : (Finset.univ.filter fun x : Fin r → Fin p =>
      (∑ j, d j * (x j).val ^ r) ≡ a [MOD p]) ⊆ primSolFinset r d a p ∪ bad := by
    intro x hx
    by_cases h : x ∈ primSolFinset r d a p
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)
  have hbad_le : bad.card ≤ p ^ (r - S.card) := by
    -- Every non-primitive solution vanishes at every j ∈ S, so it is uniquely
    -- determined by its values on Sᶜ.
    let proj : (Fin r → Fin p) → ({j : Fin r // j ∉ S} → Fin p) :=
      fun x j => x j.val
    have hinj : Set.InjOn proj (bad : Set (Fin r → Fin p)) := by
      intro x hx y hy hxy
      have hbad_zero : ∀ u ∈ bad, ∀ j ∈ S, u j = ⟨0, hp.pos⟩ := by
        intro u hu j hj
        have hu1 := (mem_sdiff.mp hu).1
        have hu2 := (mem_sdiff.mp hu).2
        simp only [mem_filter, mem_univ, true_and] at hu1
        simp only [primSolFinset, mem_filter, mem_univ, true_and, hu1, true_and, not_exists,
          not_and, not_not] at hu2
        have hdj_z : (d j : ZMod p) ≠ 0 := (mem_filter.mp hj).2
        have hdj : ¬ p ∣ d j := fun hd => hdj_z ((ZMod.natCast_eq_zero_iff (d j) p).mpr hd)
        have hpx : p ∣ (u j).val := hu2 j hdj
        exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hpx (u j).isLt)
      funext j
      by_cases hj : j ∈ S
      · rw [hbad_zero x hx j hj, hbad_zero y hy j hj]
      · exact congrFun hxy ⟨j, hj⟩
    calc
      bad.card = (bad.image proj).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({j : Fin r // j ∉ S} → Fin p) := Finset.card_le_univ _
      _ = p ^ (r - S.card) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_fin, Fintype.card_coe]
  calc
    solCount r d a p
        ≤ (primSolFinset r d a p ∪ bad).card := Finset.card_le_card hsub
    _ ≤ primSolCount r d a p + bad.card := Finset.card_union_le _ _
    _ ≤ primSolCount r d a p + p ^ (r - S.card) := Nat.add_le_add_left hbad_le _

/-- Hensel lifting for primitive solutions modulo `p`: when `p.Prime`, `¬ p ∣ r`, `r ≥ 1`,
and `k ≥ 1`, each primitive solution mod `p` lifts to at least `p ^ ((k - 1) * (r - 1))`
solutions modulo `p ^ k`. -/
theorem large_prime_hensel_lift {r p k a : ℕ} {d : Fin r → ℕ}
    (hr : 1 ≤ r) (hp : p.Prime) (hpr : ¬ p ∣ r) (hk : 1 ≤ k) :
    primSolCount r d a p * p ^ ((k - 1) * (r - 1)) ≤ solCount r d a (p ^ k) := by
  classical
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp.pos
  set b := k - 1
  have hbk : 1 + b = k := by omega
  have hpb_pos : 0 < p ^ b := Nat.pow_pos hp.pos
  have hpow_mul : p * p ^ b = p ^ k := by
    rw [← pow_succ', show b + 1 = k by omega]
  set m := r - 1
  have hm1 : m + 1 = r := by omega
  -- For each primitive solution x and each choice of lifts on the r - 1 other coordinates,
  -- construct a unique lift of the chosen active coordinate via LocalLift.
  let chooseIdx (x : Fin r → Fin p) (hx : x ∈ primSolFinset r d a p) : Fin r :=
    Classical.choose ((mem_filter.mp hx).2.2)
  have hchoose_spec (x : Fin r → Fin p) (hx : x ∈ primSolFinset r d a p) :
      ¬ p ∣ d (chooseIdx x hx) ∧ ¬ p ∣ (x (chooseIdx x hx)).val :=
    Classical.choose_spec ((mem_filter.mp hx).2.2)
  let tailVal (x : Fin r → Fin p) (j0 : Fin r)
      (z : {j : Fin r // j ≠ j0} → Fin (p ^ b)) (j : Fin r) (hj : j ≠ j0) : ℕ :=
    (x j).val + p * (z ⟨j, hj⟩).val
  have htail_lt (x : Fin r → Fin p) (j0 : Fin r)
      (z : {j : Fin r // j ≠ j0} → Fin (p ^ b)) (j : Fin r) (hj : j ≠ j0) :
      tailVal x j0 z j hj < p ^ k := by
    have hz : (z ⟨j, hj⟩).val + 1 ≤ p ^ b := (z ⟨j, hj⟩).isLt
    have hmul : p * (z ⟨j, hj⟩).val + p ≤ p * p ^ b := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left p hz
    have hx : (x j).val < p := (x j).isLt
    unfold tailVal
    omega
  have hexists_w : ∀ (x : Fin r → Fin p) (hx : x ∈ primSolFinset r d a p)
      (z : {j : Fin r // j ≠ chooseIdx x hx} → Fin (p ^ b)),
      ∃ w : Fin (p ^ b),
        d (chooseIdx x hx) * ((x (chooseIdx x hx)).val + p * w.val) ^ r +
          ∑ j ∈ Finset.univ.erase (chooseIdx x hx),
            d j * (if hj : j ≠ chooseIdx x hx then tailVal x (chooseIdx x hx) z j hj else 0) ^ r ≡
          a [MOD p ^ k] := by
    intro x hx z
    let j0 := chooseIdx x hx
    let d0 := d j0
    let x0 := (x j0).val
    have hspec := hchoose_spec x hx
    have hcop_r : p.Coprime r := (Nat.Prime.coprime_iff_not_dvd hp).2 hpr
    have hcop_d0 : p.Coprime d0 := (Nat.Prime.coprime_iff_not_dvd hp).2 hspec.1
    have hcop_x0 : p.Coprime x0 := (Nat.Prime.coprime_iff_not_dvd hp).2 hspec.2
    have hcop_coeff : p.Coprime (r * d0 * x0 ^ m) :=
      (hcop_r.mul_right hcop_d0).mul_right (hcop_x0.pow_right m)
    let f : ℕ → ℕ := fun w => d0 * w ^ 2 * shiftTail m x0 (p * w)
    have hf_stable : ∀ mod w₁ w₂, w₁ ≡ w₂ [MOD mod] → f w₁ ≡ f w₂ [MOD mod] := by
      intro mod w₁ w₂ hw
      unfold f
      exact ((Nat.ModEq.refl d0).mul (hw.pow 2)).mul (shiftTail_stable m x0 mod _ _ (hw.mul_left p))
    have hbij := LocalObstruction.lifting_permutation p (r * d0 * x0 ^ m) hp.pos hcop_coeff f hf_stable b
    let S : ℕ := ∑ j ∈ Finset.univ.erase j0,
      d j * (if hj : j ≠ j0 then tailVal x j0 z j hj else 0) ^ r
    have hS_mod : S ≡ ∑ j ∈ Finset.univ.erase j0, d j * (x j).val ^ r [MOD p] := by
      refine finset_sum_modEq _ fun j hj => ?_
      have hne : j ≠ j0 := (mem_erase.mp hj).1
      have hval : (if hj' : j ≠ j0 then tailVal x j0 z j hj' else 0) =
          (x j).val + p * (z ⟨j, hne⟩).val := by simp [hne, tailVal]
      rw [hval]
      have h1 : (x j).val + p * (z ⟨j, hne⟩).val ≡ (x j).val [MOD p] := by
        simp [Nat.ModEq, Nat.add_mul_mod_self_left]
      exact (h1.pow r).mul_left (d j)
    let T : ℕ := (a + (p ^ k - S % p ^ k)) % p ^ k
    have hTS : T + S ≡ a [MOD p ^ k] := by
      have h1 : T ≡ a + (p ^ k - S % p ^ k) [MOD p ^ k] := Nat.mod_modEq _ _
      have h2 : T + S ≡ a + (p ^ k - S % p ^ k) + S % p ^ k [MOD p ^ k] :=
        h1.add (Nat.mod_modEq S (p ^ k)).symm
      have hltS : S % p ^ k < p ^ k := Nat.mod_lt _ hpk_pos
      have h3 : a + (p ^ k - S % p ^ k) + S % p ^ k = a + p ^ k := by omega
      rw [h3] at h2
      exact h2.trans (by simp [Nat.ModEq])
    have hTd0 : T ≡ d0 * x0 ^ r [MOD p] := by
      have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
      have h1 : T + S ≡ a [MOD p] := hTS.of_dvd hp_dvd_pk
      have hsol : (∑ j : Fin r, d j * (x j).val ^ r) ≡ a [MOD p] := (mem_filter.mp hx).2.1
      have h2 : d0 * x0 ^ r + ∑ j ∈ Finset.univ.erase j0, d j * (x j).val ^ r =
          ∑ j : Fin r, d j * (x j).val ^ r :=
        Finset.add_sum_erase Finset.univ (fun j : Fin r => d j * (x j).val ^ r) (mem_univ j0)
      have h3 : d0 * x0 ^ r + S ≡ a [MOD p] := by
        have := (Nat.ModEq.refl (d0 * x0 ^ r)).add hS_mod
        rw [h2] at this
        exact this.trans hsol
      exact Nat.ModEq.add_right_cancel' S (h1.trans h3.symm)
    let diff : ℕ := (T + (p ^ k - (d0 * x0 ^ r) % p ^ k)) % p ^ k
    have hdiff_d0 : d0 * x0 ^ r + diff ≡ T [MOD p ^ k] := by
      have h1 : diff ≡ T + (p ^ k - (d0 * x0 ^ r) % p ^ k) [MOD p ^ k] := Nat.mod_modEq _ _
      have h2 : (d0 * x0 ^ r) % p ^ k + diff ≡
          (d0 * x0 ^ r) % p ^ k + (T + (p ^ k - (d0 * x0 ^ r) % p ^ k)) [MOD p ^ k] :=
        (Nat.ModEq.refl _).add h1
      have hlt0 : (d0 * x0 ^ r) % p ^ k < p ^ k := Nat.mod_lt _ hpk_pos
      have h3 : (d0 * x0 ^ r) % p ^ k + (T + (p ^ k - (d0 * x0 ^ r) % p ^ k)) = T + p ^ k := by
        omega
      rw [h3] at h2
      have h4 : d0 * x0 ^ r + diff ≡ (d0 * x0 ^ r) % p ^ k + diff [MOD p ^ k] :=
        (Nat.mod_modEq _ _).symm.add_right _
      exact h4.trans (h2.trans (by simp [Nat.ModEq]))
    have hp_dvd_diff : p ∣ diff := by
      have h1 : d0 * x0 ^ r + diff ≡ d0 * x0 ^ r [MOD p] :=
        (hdiff_d0.of_dvd (dvd_pow_self p (by omega))).trans hTd0
      have h2 : diff ≡ 0 [MOD p] := Nat.ModEq.add_left_cancel' (d0 * x0 ^ r) (by simpa using h1)
      exact Nat.modEq_zero_iff_dvd.mp h2
    let q : ℕ := diff / p
    have hq_eq : p * q = diff := Nat.mul_div_cancel' hp_dvd_diff
    obtain ⟨w, hw⟩ := hbij.2 ⟨q % p ^ b, Nat.mod_lt _ hpb_pos⟩
    have hw_mod : r * d0 * x0 ^ m * w.val + p * f w.val ≡ q [MOD p ^ b] := congrArg Fin.val hw
    have hmul_mod : p * (r * d0 * x0 ^ m * w.val + p * f w.val) ≡ p * q [MOD p ^ k] := by
      rw [← hpow_mul]
      exact hw_mod.mul_left' p
    have hformula : d0 * (x0 + p * w.val) ^ r =
        d0 * x0 ^ r + p * (r * d0 * x0 ^ m * w.val + p * f w.val) := by
      rw [← hm1, shiftTail_formula]
      unfold f
      ring
    refine ⟨w, ?_⟩
    have hstep1 : d0 * (x0 + p * w.val) ^ r ≡ T [MOD p ^ k] := by
      rw [hformula]
      have hadd : d0 * x0 ^ r + p * (r * d0 * x0 ^ m * w.val + p * f w.val) ≡
          d0 * x0 ^ r + p * q [MOD p ^ k] := (Nat.ModEq.refl _).add hmul_mod
      rw [hq_eq] at hadd
      exact hadd.trans hdiff_d0
    exact (hstep1.add_right S).trans hTS
  -- Embed Σ (x : primSolFinset), ({j // j ≠ chooseIdx x} → Fin (p^b)) injectively into solutions
  let Dom := Σ (x : primSolFinset r d a p), ({j : Fin r // j ≠ chooseIdx x.val x.property} → Fin (p ^ b))
  let buildLift (pair : Dom) : Fin r → Fin (p ^ k) :=
    let x := pair.1.val
    let hx := pair.1.property
    let j0 := chooseIdx x hx
    let z := pair.2
    fun j =>
      if hj : j = j0 then
        ⟨(x j0).val + p * (Classical.choose (hexists_w x hx z)).val, by
          have hw : (Classical.choose (hexists_w x hx z)).val + 1 ≤ p ^ b :=
            (Classical.choose (hexists_w x hx z)).isLt
          have hmul : p * (Classical.choose (hexists_w x hx z)).val + p ≤ p * p ^ b := by
            rw [← mul_add_one]; exact Nat.mul_le_mul_left p hw
          have hx0 : (x j0).val < p := (x j0).isLt
          omega⟩
      else ⟨tailVal x j0 z j hj, htail_lt x j0 z j hj⟩
  have hbuild_mem : ∀ pair : Dom, buildLift pair ∈ Finset.univ.filter (fun y : Fin r → Fin (p ^ k) =>
      (∑ j, d j * (y j).val ^ r) ≡ a [MOD p ^ k]) := by
    intro ⟨⟨x, hx⟩, z⟩
    simp only [mem_filter, mem_univ, true_and]
    let j0 := chooseIdx x hx
    rw [← Finset.add_sum_erase _ _ (mem_univ j0)]
    have h0 : d j0 * (buildLift ⟨⟨x, hx⟩, z⟩ j0).val ^ r =
        d j0 * ((x j0).val + p * (Classical.choose (hexists_w x hx z)).val) ^ r := by
      simp [buildLift, j0]
    have hrest : (∑ j ∈ Finset.univ.erase j0, d j * (buildLift ⟨⟨x, hx⟩, z⟩ j).val ^ r) =
        ∑ j ∈ Finset.univ.erase j0,
          d j * (if hj : j ≠ j0 then tailVal x j0 z j hj else 0) ^ r := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ j0 := (mem_erase.mp hj).1
      simp [buildLift, j0, hne]
    rw [h0, hrest]
    exact Classical.choose_spec (hexists_w x hx z)
  have hbuild_inj : Function.Injective buildLift := by
    intro ⟨⟨x₁, hx₁⟩, z₁⟩ ⟨⟨x₂, hx₂⟩, z₂⟩ heq
    have hx_eq : x₁ = x₂ := by
      funext j
      have hval : (buildLift ⟨⟨x₁, hx₁⟩, z₁⟩ j).val = (buildLift ⟨⟨x₂, hx₂⟩, z₂⟩ j).val :=
        congrArg (fun f => (f j).val) heq
      have hmod1 : (buildLift ⟨⟨x₁, hx₁⟩, z₁⟩ j).val % p = (x₁ j).val := by
        by_cases hj : j = chooseIdx x₁ hx₁
        · subst hj
          simp [buildLift, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x₁ _).isLt]
        · simp [buildLift, hj, tailVal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x₁ j).isLt]
      have hmod2 : (buildLift ⟨⟨x₂, hx₂⟩, z₂⟩ j).val % p = (x₂ j).val := by
        by_cases hj : j = chooseIdx x₂ hx₂
        · subst hj
          simp [buildLift, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x₂ _).isLt]
        · simp [buildLift, hj, tailVal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x₂ j).isLt]
      apply Fin.ext
      rw [← hmod1, ← hmod2, hval]
    subst hx_eq
    have hz_eq : z₁ = z₂ := by
      funext ⟨j, hj⟩
      have hval : (buildLift ⟨⟨x₁, hx₁⟩, z₁⟩ j).val = (buildLift ⟨⟨x₁, hx₂⟩, z₂⟩ j).val :=
        congrArg (fun f => (f j).val) heq
      simp only [buildLift, hj, dite_false, tailVal] at hval
      apply Fin.ext
      have hmul : p * (z₁ ⟨j, hj⟩).val = p * (z₂ ⟨j, hj⟩).val := by omega
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
    subst hz_eq
    rfl
  have hcard_dom : Fintype.card Dom = primSolCount r d a p * p ^ (b * (r - 1)) := by
    rw [Fintype.card_sigma]
    have hfiber : ∀ x : primSolFinset r d a p,
        Fintype.card ({j : Fin r // j ≠ chooseIdx x.val x.property} → Fin (p ^ b)) =
          p ^ (b * (r - 1)) := by
      intro x
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique, ← pow_mul]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    rfl
  rw [← hcard_dom]
  unfold solCount
  calc
    Fintype.card Dom = (Finset.univ.image buildLift).card := by
      rw [Finset.card_image_of_injective _ hbuild_inj, Finset.card_univ]
    _ ≤ _ := Finset.card_le_card fun y hy => by
      obtain ⟨pair, _, rfl⟩ := mem_image.mp hy
      exact hbuild_mem pair

/-- Good large-prime normalized lower bound: if `p > primeCutoff r` divides no `d j`,
and either `(4 ≤ r ∧ ¬ p ∣ a)` or `5 ≤ r`, then for every `k ≥ 1`,
`1 - C / (p * √p) ≤ solCount r d a (p^k) / (p^k)^(r - 1)`. -/
theorem large_good_prime_lower {r p k a : ℕ} {d : Fin r → ℕ}
    (hp : p.Prime) (hgt : primeCutoff r < p) (hk : 1 ≤ k)
    (hgood : ∀ j : Fin r, ¬ p ∣ d j)
    (hcond : (4 ≤ r ∧ ¬ p ∣ a) ∨ 5 ≤ r) :
    (1 : ℝ) - (constC r : ℝ) / ((p : ℝ) * Real.sqrt p) ≤
      (solCount r d a (p ^ k) : ℝ) / ((p ^ k : ℝ) ^ (r - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr : 4 ≤ r := by rcases hcond with ⟨h4, _⟩ | h5 <;> omega
  have hr1 : 1 ≤ r := by omega
  have hpr : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt (by omega) ((lt_primeCutoff r).trans hgt)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsq_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hp1
  have hsq_sq : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  -- Every coordinate is active mod p, so S.card = r
  set S := Finset.univ.filter fun j : Fin r => (d j : ZMod p) ≠ 0
  have hS_univ : S = Finset.univ := by
    ext j
    simp only [S, mem_filter, mem_univ, true_and, iff_true]
    intro h
    exact hgood j ((ZMod.natCast_eq_zero_iff (d j) p).mp h)
  have hS_card : S.card = r := by rw [hS_univ, Finset.card_univ, Fintype.card_fin]
  -- Lower bound primSolCount r d a p in terms of p^(r - 1) and C / (p * √p)
  have hprim : (p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ) ≤
      (constC r : ℝ) * (p : ℝ) ^ (r - 1) / ((p : ℝ) * Real.sqrt p) := by
    rw [le_div_iff₀ (mul_pos hp_pos hsq_pos)]
    have hp_pow_sq : (p : ℝ) ^ (r - 1) = (Real.sqrt p) ^ (2 * (r - 1)) := by
      rw [pow_mul, hsq_sq]
    have hp3_sq : (p : ℝ) * Real.sqrt p = (Real.sqrt p) ^ 3 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hsq_sq]
    rcases hcond with ⟨hr4, hpa⟩ | hr5
    · -- Case r ≥ 4 and ¬ p ∣ a
      have heq := primSolCount_eq_of_not_dvd d hr1 hpa
      have herr := solCount_prime_error_nonzero hr1 d hpa
      change (p : ℝ) * |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| ≤
        ((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ (S.card + 1) at herr
      rw [hS_card, Nat.sub_self, pow_zero, mul_one] at herr
      have hdiff : (p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ) ≤
          |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| := by
        rw [heq, abs_sub_comm]
        exact le_abs_self _
      calc
        ((p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ)) * ((p : ℝ) * Real.sqrt p)
            = ((p : ℝ) * ((p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ))) * Real.sqrt p := by ring
        _ ≤ ((p : ℝ) * |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)|) * Real.sqrt p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hp_pos.le) hsq_pos.le
        _ ≤ (((r - 1 : ℕ) : ℝ) ^ r * (Real.sqrt p) ^ (r + 1)) * Real.sqrt p :=
            mul_le_mul_of_nonneg_right herr hsq_pos.le
        _ = ((r - 1 : ℕ) : ℝ) ^ r * (Real.sqrt p) ^ (r + 2) := by
            rw [mul_assoc, ← pow_succ]
        _ ≤ (constC r : ℝ) * (Real.sqrt p) ^ (2 * (r - 1)) := by
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · unfold constC; push_cast; linarith
            · exact pow_le_pow_right₀ hsq_ge1 (by omega)
        _ = (constC r : ℝ) * (p : ℝ) ^ (r - 1) := by rw [hp_pow_sq]
    · -- Case r ≥ 5, arbitrary a
      have herr := solCount_prime_error_general (p := p) hr1 d a
      change |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| ≤
        ((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ S.card at herr
      rw [hS_card, Nat.sub_self, pow_zero, mul_one] at herr
      have hnp : (solCount r d a p : ℝ) ≤ (primSolCount r d a p : ℝ) + 1 := by
        have hnat := solCount_le_primSolCount_add (p := p) (a := a) d
        change solCount r d a p ≤ primSolCount r d a p + p ^ (r - S.card) at hnat
        rw [hS_card, Nat.sub_self, pow_zero] at hnat
        exact_mod_cast hnat
      have hdiff : (p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ) ≤
          ((r - 1 : ℕ) : ℝ) ^ r * (Real.sqrt p) ^ r + 1 := by
        have habs : (p : ℝ) ^ (r - 1) - (solCount r d a p : ℝ) ≤
            |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
      have h1_le_sq : (1 : ℝ) ≤ (Real.sqrt p) ^ r := one_le_pow₀ hsq_ge1
      calc
        ((p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ)) * ((p : ℝ) * Real.sqrt p)
            ≤ (((r - 1 : ℕ) : ℝ) ^ r * (Real.sqrt p) ^ r + 1) * (Real.sqrt p) ^ 3 := by
              rw [hp3_sq]
              exact mul_le_mul_of_nonneg_right hdiff (by positivity)
        _ ≤ (((r - 1 : ℕ) : ℝ) ^ r * (Real.sqrt p) ^ r + (Real.sqrt p) ^ r) * (Real.sqrt p) ^ 3 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              linarith
        _ = (((r - 1 : ℕ) : ℝ) ^ r + 1) * (Real.sqrt p) ^ (r + 3) := by
              rw [← add_one_mul, mul_assoc, ← pow_add]
        _ = (constC r : ℝ) * (Real.sqrt p) ^ (r + 3) := by unfold constC; push_cast; rfl
        _ ≤ (constC r : ℝ) * (Real.sqrt p) ^ (2 * (r - 1)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsq_ge1 (by omega)) (by positivity)
        _ = (constC r : ℝ) * (p : ℝ) ^ (r - 1) := by rw [hp_pow_sq]
  -- Combine with Hensel lifting from mod p to mod p^k
  have hlift : (primSolCount r d a p : ℝ) * (p : ℝ) ^ ((k - 1) * (r - 1)) ≤
      (solCount r d a (p ^ k) : ℝ) := by
    exact_mod_cast large_prime_hensel_lift hr1 hp hpr hk
  have hden_pos : (0 : ℝ) < ((p ^ k : ℝ) ^ (r - 1)) := by positivity
  have hden_eq : ((p ^ k : ℝ) ^ (r - 1)) = (p : ℝ) ^ (r - 1) * (p : ℝ) ^ ((k - 1) * (r - 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have : 1 + (k - 1) = k := by omega
    calc
      k * (r - 1) = (1 + (k - 1)) * (r - 1) := by rw [this]
      _ = (r - 1) + (k - 1) * (r - 1) := by ring
  rw [le_div_iff₀ hden_pos]
  calc
    (1 - (constC r : ℝ) / ((p : ℝ) * Real.sqrt p)) * ((p ^ k : ℝ) ^ (r - 1))
        = ((p : ℝ) ^ (r - 1) - (constC r : ℝ) * (p : ℝ) ^ (r - 1) / ((p : ℝ) * Real.sqrt p)) *
            (p : ℝ) ^ ((k - 1) * (r - 1)) := by
          rw [hden_eq]; ring
    _ ≤ (primSolCount r d a p : ℝ) * (p : ℝ) ^ ((k - 1) * (r - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith
    _ ≤ (solCount r d a (p ^ k) : ℝ) := hlift

/-- Bad large-prime normalized lower bound: if `p > primeCutoff r` divides at most
one coordinate `d j`, and either `(4 ≤ r ∧ ¬ p ∣ a)` or `5 ≤ r`, then for every `k ≥ 1`,
`1 / 2 ≤ solCount r d a (p^k) / (p^k)^(r - 1)`. -/
theorem large_bad_prime_lower {r p k a : ℕ} {d : Fin r → ℕ}
    (hp : p.Prime) (hgt : primeCutoff r < p) (hk : 1 ≤ k)
    (hdisj : ∀ i j : Fin r, p ∣ d i → p ∣ d j → i = j)
    (hcond : (4 ≤ r ∧ ¬ p ∣ a) ∨ 5 ≤ r) :
    (1 / 2 : ℝ) ≤ (solCount r d a (p ^ k) : ℝ) / ((p ^ k : ℝ) ^ (r - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr : 4 ≤ r := by rcases hcond with ⟨h4, _⟩ | h5 <;> omega
  have hr1 : 1 ≤ r := by omega
  have hpr : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt (by omega) ((lt_primeCutoff r).trans hgt)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsq_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt p := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hp1
  have hsq_sq : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  -- Note: if no d j is divisible by p, apply large_good_prime_lower directly!
  by_cases hgood : ∀ j : Fin r, ¬ p ∣ d j
  · have h := large_good_prime_lower hp hgt hk hgood hcond
    have hC_pos : (1 : ℝ) ≤ (constC r : ℝ) := by exact_mod_cast constC_pos r
    have h2C : 2 * (constC r : ℝ) ≤ (p : ℝ) * Real.sqrt p := by
      have hp_ge : ((8 * constC r) ^ 2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (primeCutoff_ge_sq r).trans hgt.le
      have h2le : 2 * (constC r : ℝ) ≤ (p : ℝ) := by nlinarith
      calc
        2 * (constC r : ℝ) ≤ (p : ℝ) := h2le
        _ = (p : ℝ) * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) * Real.sqrt p := mul_le_mul_of_nonneg_left hsq_ge1 hp_pos.le
    have hfrac : (constC r : ℝ) / ((p : ℝ) * Real.sqrt p) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos hp_pos hsq_pos) (by norm_num)]
      linarith
    linarith
  · -- Exactly one coordinate j0 has p ∣ d j0, so S.card = r - 1
    push Not at hgood
    obtain ⟨j0, hj0⟩ := hgood
    set S := Finset.univ.filter fun j : Fin r => (d j : ZMod p) ≠ 0
    have hS_eq : S = Finset.univ.erase j0 := by
      ext j
      simp only [S, mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · intro hne heq
        subst heq
        exact hne ((ZMod.natCast_eq_zero_iff (d j) p).mpr hj0)
      · intro hne hzero
        exact hne (hdisj j j0 ((ZMod.natCast_eq_zero_iff (d j) p).mp hzero) hj0)
    have hS_card : S.card = r - 1 := by
      rw [hS_eq, Finset.card_erase_of_mem (mem_univ j0), Finset.card_univ, Fintype.card_fin]
    have hC_le_half_p : (constC r : ℝ) ≤ (p : ℝ) / 2 := by
      have hC1 : (1 : ℝ) ≤ (constC r : ℝ) := by exact_mod_cast constC_pos r
      have hp_ge : ((8 * constC r) ^ 2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (primeCutoff_ge_sq r).trans hgt.le
      nlinarith
    have hpow_C : ((r - 1 : ℕ) : ℝ) ^ (r - 1) ≤ ((r - 1 : ℕ) : ℝ) ^ r := by
      have hr1_ge1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
        have : 1 ≤ r - 1 := by omega
        exact_mod_cast this
      exact pow_le_pow_right₀ hr1_ge1 (Nat.sub_le r 1)
    have hp_pow_sq : (p : ℝ) ^ (r - 1) = (Real.sqrt p) ^ (2 * (r - 1)) := by
      rw [pow_mul, hsq_sq]
    have hprim : (p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ) ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (r - 1) := by
      rcases hcond with ⟨hr4, hpa⟩ | hr5
      · -- Case r ≥ 4 and ¬ p ∣ a
        have heq := primSolCount_eq_of_not_dvd d hr1 hpa
        have herr := solCount_prime_error_nonzero hr1 d hpa
        change (p : ℝ) * |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| ≤
          ((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ (S.card + 1) at herr
        rw [hS_card, show r - (r - 1) = 1 by omega, show r - 1 + 1 = r by omega, pow_one] at herr
        have herr' : |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| ≤
            ((r - 1 : ℕ) : ℝ) ^ (r - 1) * (Real.sqrt p) ^ r := by
          have hmul : (p : ℝ) * |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| ≤
              (p : ℝ) * (((r - 1 : ℕ) : ℝ) ^ (r - 1) * (Real.sqrt p) ^ r) := by
            linarith
          exact le_of_mul_le_mul_left hmul hp_pos
        have hdiff : (p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ) ≤
            ((r - 1 : ℕ) : ℝ) ^ (r - 1) * (Real.sqrt p) ^ r := by
          rw [heq]
          have : (p : ℝ) ^ (r - 1) - (solCount r d a p : ℝ) ≤
              |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| := by
            rw [abs_sub_comm]; exact le_abs_self _
          exact this.trans herr'
        have hC_bound : ((r - 1 : ℕ) : ℝ) ^ (r - 1) ≤ (p : ℝ) / 2 := by
          have : ((r - 1 : ℕ) : ℝ) ^ r ≤ (constC r : ℝ) := by unfold constC; push_cast; linarith
          linarith
        calc
          (p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ)
              ≤ ((r - 1 : ℕ) : ℝ) ^ (r - 1) * (Real.sqrt p) ^ r := hdiff
          _ ≤ ((p : ℝ) / 2) * (Real.sqrt p) ^ r :=
              mul_le_mul_of_nonneg_right hC_bound (by positivity)
          _ = (1 / 2 : ℝ) * ((Real.sqrt p) ^ 2 * (Real.sqrt p) ^ r) := by rw [hsq_sq]; ring
          _ = (1 / 2 : ℝ) * (Real.sqrt p) ^ (r + 2) := by rw [← pow_add, add_comm 2 r]
          _ ≤ (1 / 2 : ℝ) * (Real.sqrt p) ^ (2 * (r - 1)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsq_ge1 (by omega)) (by norm_num)
          _ = (1 / 2 : ℝ) * (p : ℝ) ^ (r - 1) := by rw [hp_pow_sq]
      · -- Case r ≥ 5, arbitrary a
        have herr := solCount_prime_error_general (p := p) hr1 d a
        change |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| ≤
          ((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ S.card at herr
        rw [hS_card, show r - (r - 1) = 1 by omega, pow_one] at herr
        have hnp : (solCount r d a p : ℝ) ≤ (primSolCount r d a p : ℝ) + (p : ℝ) := by
          have hnat := solCount_le_primSolCount_add (p := p) (a := a) d
          change solCount r d a p ≤ primSolCount r d a p + p ^ (r - S.card) at hnat
          rw [hS_card, show r - (r - 1) = 1 by omega, pow_one] at hnat
          exact_mod_cast hnat
        have hdiff : (p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ) ≤
            ((r - 1 : ℕ) : ℝ) ^ (r - 1) * (p : ℝ) * (Real.sqrt p) ^ (r - 1) + (p : ℝ) := by
          have habs : (p : ℝ) ^ (r - 1) - (solCount r d a p : ℝ) ≤
              |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
        have hsq_ge1_pow : (1 : ℝ) ≤ (Real.sqrt p) ^ (r - 1) := one_le_pow₀ hsq_ge1
        have hsum_le : ((r - 1 : ℕ) : ℝ) ^ (r - 1) * (p : ℝ) * (Real.sqrt p) ^ (r - 1) + (p : ℝ) ≤
            (constC r : ℝ) * (p : ℝ) * (Real.sqrt p) ^ (r - 1) := by
          have h1 : (p : ℝ) ≤ (p : ℝ) * (Real.sqrt p) ^ (r - 1) := by
            simpa using mul_le_mul_of_nonneg_left hsq_ge1_pow hp_pos.le
          have hCeq : (constC r : ℝ) = ((r - 1 : ℕ) : ℝ) ^ r + 1 := by unfold constC; push_cast; rfl
          have h2 : ((r - 1 : ℕ) : ℝ) ^ (r - 1) * (p : ℝ) * (Real.sqrt p) ^ (r - 1) ≤
              ((r - 1 : ℕ) : ℝ) ^ r * (p : ℝ) * (Real.sqrt p) ^ (r - 1) := by
            have := mul_le_mul_of_nonneg_right hpow_C (mul_nonneg hp_pos.le (by positivity : 0 ≤ (Real.sqrt p) ^ (r - 1)))
            linarith
          rw [hCeq]
          linarith
        calc
          (p : ℝ) ^ (r - 1) - (primSolCount r d a p : ℝ)
              ≤ (constC r : ℝ) * (p : ℝ) * (Real.sqrt p) ^ (r - 1) := hdiff.trans hsum_le
          _ ≤ ((p : ℝ) / 2) * (p : ℝ) * (Real.sqrt p) ^ (r - 1) := by
              have := mul_le_mul_of_nonneg_right hC_le_half_p (mul_nonneg hp_pos.le (by positivity : 0 ≤ (Real.sqrt p) ^ (r - 1)))
              linarith
          _ = (1 / 2 : ℝ) * ((Real.sqrt p) ^ 2 * (Real.sqrt p) ^ 2 * (Real.sqrt p) ^ (r - 1)) := by
              rw [hsq_sq]; ring
          _ = (1 / 2 : ℝ) * (Real.sqrt p) ^ (r + 3) := by
              rw [← pow_add, ← pow_add]
              congr 2; omega
          _ ≤ (1 / 2 : ℝ) * (Real.sqrt p) ^ (2 * (r - 1)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsq_ge1 (by omega)) (by norm_num)
          _ = (1 / 2 : ℝ) * (p : ℝ) ^ (r - 1) := by rw [hp_pow_sq]
    -- Lift via large_prime_hensel_lift
    have hlift : (primSolCount r d a p : ℝ) * (p : ℝ) ^ ((k - 1) * (r - 1)) ≤
        (solCount r d a (p ^ k) : ℝ) := by
      exact_mod_cast large_prime_hensel_lift hr1 hp hpr hk
    have hden_pos : (0 : ℝ) < ((p ^ k : ℝ) ^ (r - 1)) := by positivity
    have hden_eq : ((p ^ k : ℝ) ^ (r - 1)) = (p : ℝ) ^ (r - 1) * (p : ℝ) ^ ((k - 1) * (r - 1)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have : 1 + (k - 1) = k := by omega
      calc
        k * (r - 1) = (1 + (k - 1)) * (r - 1) := by rw [this]
        _ = (r - 1) + (k - 1) * (r - 1) := by ring
    rw [le_div_iff₀ hden_pos]
    calc
      (1 / 2 : ℝ) * ((p ^ k : ℝ) ^ (r - 1))
          = ((1 / 2 : ℝ) * (p : ℝ) ^ (r - 1)) * (p : ℝ) ^ ((k - 1) * (r - 1)) := by
            rw [hden_eq]; ring
      _ ≤ (primSolCount r d a p : ℝ) * (p : ℝ) ^ ((k - 1) * (r - 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
      _ ≤ (solCount r d a (p ^ k) : ℝ) := hlift

end Erdos940
