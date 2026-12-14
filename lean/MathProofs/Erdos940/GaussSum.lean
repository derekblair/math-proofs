import MathProofs.Erdos940.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.GCD.Basic

open scoped BigOperators
open Finset

namespace Erdos940

/-! ### Elementary roots of unity and finite-field Gauss sums -/

/-- `rootOfUnity N k = exp(2πi k / N)`. -/
noncomputable def rootOfUnity (N k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

theorem rootOfUnity_norm (N k : ℕ) : ‖rootOfUnity N k‖ = 1 := by
  unfold rootOfUnity
  exact Complex.norm_exp_ofReal_mul_I _

theorem rootOfUnity_zero (N : ℕ) : rootOfUnity N 0 = 1 := by
  simp [rootOfUnity]

theorem rootOfUnity_add (N a b : ℕ) :
    rootOfUnity N (a + b) = rootOfUnity N a * rootOfUnity N b := by
  unfold rootOfUnity
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rootOfUnity_mul (N a b : ℕ) :
    rootOfUnity N (a * b) = (rootOfUnity N a) ^ b := by
  induction b with
  | zero => simp [rootOfUnity_zero]
  | succ b ih =>
    rw [Nat.mul_succ, rootOfUnity_add, ih, pow_succ]

theorem rootOfUnity_self {N : ℕ} (hN : N ≠ 0) : rootOfUnity N N = 1 := by
  unfold rootOfUnity
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have harg : (2 * Real.pi * (N : ℝ) / (N : ℝ)) = 2 * Real.pi := by
    field_simp [hN']
  rw [harg]
  push_cast
  exact Complex.exp_two_pi_mul_I

theorem rootOfUnity_mod {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    rootOfUnity N (k % N) = rootOfUnity N k := by
  conv_rhs => rw [← Nat.mod_add_div k N]
  rw [rootOfUnity_add, rootOfUnity_mul, rootOfUnity_self hN, one_pow, mul_one]

theorem rootOfUnity_modEq {N a b : ℕ} (hN : N ≠ 0) (h : a ≡ b [MOD N]) :
    rootOfUnity N a = rootOfUnity N b := by
  rw [← rootOfUnity_mod hN a, ← rootOfUnity_mod hN b, h]

theorem rootOfUnity_eq_one_iff {N k : ℕ} (hN : N ≠ 0) :
    rootOfUnity N k = 1 ↔ N ∣ k := by
  unfold rootOfUnity
  have harg : (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by
    push_cast; ring
  rw [harg]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN

theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem star_eq_inv_of_norm_one {z w : ℂ} (hz : ‖z‖ = 1) (hzw : z * w = 1) :
    star z = w := by
  have hmul : z * star z = 1 := by
    rw [mul_star_eq_norm_sq, hz]
    norm_num
  have hne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  exact mul_left_cancel₀ hne (hmul.trans hzw.symm)

/-- Orthogonality of `N`-th roots of unity:
`∑ k : Fin N, exp(2πi k m / N) = N` if `N ∣ m` else `0`. -/
theorem sum_rootOfUnity {N : ℕ} (hN : 0 < N) (m : ℕ) :
    (∑ k : Fin N, rootOfUnity N (k.val * m)) = if N ∣ m then (N : ℂ) else 0 := by
  have hN0 : N ≠ 0 := hN.ne'
  by_cases hdvd : N ∣ m
  · simp only [hdvd, ite_true]
    have h1 : ∀ k : Fin N, rootOfUnity N (k.val * m) = 1 := fun k =>
      (rootOfUnity_eq_one_iff hN0).2 (dvd_mul_of_dvd_right hdvd k.val)
    simp [h1]
  · simp only [hdvd, ite_false]
    set ζ := rootOfUnity N m
    have hζ_ne : ζ ≠ 1 := fun h => hdvd ((rootOfUnity_eq_one_iff hN0).1 h)
    have hζN : ζ ^ N = 1 := by
      rw [← rootOfUnity_mul, mul_comm]
      exact (rootOfUnity_eq_one_iff hN0).2 (dvd_mul_right N m)
    set S : ℂ := ∑ k : Fin N, rootOfUnity N (k.val * m)
    have hshift : ζ * S = S := by
      rw [Finset.mul_sum]
      let e : Fin N ≃ Fin N :=
        { toFun := fun k => ⟨(k.val + 1) % N, Nat.mod_lt _ hN⟩
          invFun := fun k => ⟨(k.val + (N - 1)) % N, Nat.mod_lt _ hN⟩
          left_inv := fun k => by
            apply Fin.ext
            dsimp
            rw [Nat.mod_add_mod, show k.val + 1 + (N - 1) = k.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          right_inv := fun k => by
            apply Fin.ext
            dsimp
            rw [Nat.mod_add_mod, show k.val + (N - 1) + 1 = k.val + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
      refine Fintype.sum_equiv e _ _ fun k => ?_
      have hterm : ζ * rootOfUnity N (k.val * m) = rootOfUnity N ((k.val + 1) * m) := by
        rw [Nat.add_mul, one_mul, add_comm, rootOfUnity_add]
      rw [hterm]
      apply rootOfUnity_modEq hN0
      exact (Nat.mod_modEq (k.val + 1) N).symm.mul_right m
    have hsub : (ζ - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Standard additive character `ψ(x) = exp(2πi x / p)` on `ZMod p`. -/
noncomputable def addCharP (p : ℕ) (x : ZMod p) : ℂ :=
  rootOfUnity p x.val

theorem addCharP_norm (p : ℕ) (x : ZMod p) : ‖addCharP p x‖ = 1 :=
  rootOfUnity_norm p x.val

theorem addCharP_zero {p : ℕ} [NeZero p] : addCharP p 0 = 1 := by
  simp [addCharP, rootOfUnity_zero]

theorem addCharP_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    addCharP p (x + y) = addCharP p x * addCharP p y := by
  unfold addCharP
  rw [ZMod.val_add, rootOfUnity_mod (NeZero.ne p), rootOfUnity_add]

theorem addCharP_neg {p : ℕ} [NeZero p] (x : ZMod p) :
    addCharP p (-x) = star (addCharP p x) := by
  symm
  apply star_eq_inv_of_norm_one (addCharP_norm p x)
  rw [← addCharP_add, add_neg_cancel, addCharP_zero]

theorem sum_addCharP_mul {p : ℕ} [NeZero p] (y : ZMod p) :
    (∑ t : ZMod p, addCharP p (t * y)) = if y = 0 then (p : ℂ) else 0 := by
  have hp : 0 < p := NeZero.pos p
  have hp0 : p ≠ 0 := NeZero.ne p
  let e : Fin p ≃ ZMod p :=
    { toFun := fun k => (k.val : ZMod p)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  have hsum : (∑ t : ZMod p, addCharP p (t * y)) =
      ∑ k : Fin p, rootOfUnity p (k.val * y.val) := by
    refine Fintype.sum_equiv e.symm _ _ fun t => ?_
    unfold addCharP
    rw [ZMod.val_mul, rootOfUnity_mod hp0]
    rfl
  rw [hsum, sum_rootOfUnity hp y.val]
  have hdvd : p ∣ y.val ↔ y = 0 := by
    constructor
    · intro h
      have h0 : y.val = 0 := Nat.eq_zero_of_dvd_of_lt h y.val_lt
      exact (ZMod.val_eq_zero y).mp h0
    · rintro rfl
      simp
  simp [hdvd]

/-- Chosen cyclic generator of `(ZMod p)ˣ`. -/
noncomputable def unitGen (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (ZMod p)ˣ))

theorem unitGen_mem_zpowers (p : ℕ) [Fact p.Prime] (x : (ZMod p)ˣ) :
    x ∈ Subgroup.zpowers (unitGen p) :=
  Classical.choose_spec (IsCyclic.exists_generator (α := (ZMod p)ˣ)) x

theorem unitGen_orderOf (p : ℕ) [Fact p.Prime] :
    orderOf (unitGen p) = p - 1 := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [← hcard, orderOf_eq_card_of_forall_mem_zpowers (unitGen_mem_zpowers p)]

/-- Discrete logarithm isomorphism `Fin (p - 1) ≃ (ZMod p)ˣ` induced by `unitGen p`. -/
noncomputable def unitPowEquiv (p : ℕ) [Fact p.Prime] : Fin (p - 1) ≃ (ZMod p)ˣ :=
  Equiv.ofBijective (fun k : Fin (p - 1) => (unitGen p) ^ k.val) (by
    have hp : p.Prime := Fact.out
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hord : orderOf (unitGen p) = p - 1 := unitGen_orderOf p
    have hinj : Function.Injective (fun k : Fin (p - 1) => (unitGen p) ^ k.val) := by
      intro a b hab
      apply Fin.ext
      have hmod := pow_eq_pow_iff_modEq.mp hab
      rw [hord] at hmod
      simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hmod
    exact (Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj, by rw [Fintype.card_fin, hcard]⟩)

theorem unitPowEquiv_apply (p : ℕ) [Fact p.Prime] (k : Fin (p - 1)) :
    unitPowEquiv p k = (unitGen p) ^ k.val := rfl

theorem unitPowEquiv_mul_modEq (p : ℕ) [Fact p.Prime] (u v : (ZMod p)ˣ) :
    ((unitPowEquiv p).symm (u * v)).val ≡
      ((unitPowEquiv p).symm u).val + ((unitPowEquiv p).symm v).val [MOD p - 1] := by
  have hord : orderOf (unitGen p) = p - 1 := unitGen_orderOf p
  have hpow : (unitGen p) ^ ((unitPowEquiv p).symm (u * v)).val =
      (unitGen p) ^ (((unitPowEquiv p).symm u).val + ((unitPowEquiv p).symm v).val) := by
    rw [pow_add, ← unitPowEquiv_apply, ← unitPowEquiv_apply, ← unitPowEquiv_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hmod := pow_eq_pow_iff_modEq.mp hpow
  rwa [hord] at hmod

theorem unitPowEquiv_one (p : ℕ) [Fact p.Prime] :
    ((unitPowEquiv p).symm 1).val = 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have h0 : unitPowEquiv p ⟨0, hp1⟩ = 1 := by
    rw [unitPowEquiv_apply]
    simp
  have := (unitPowEquiv p).symm_apply_apply ⟨0, hp1⟩
  rw [h0] at this
  exact congrArg Fin.val this

/-- Multiplicative characters `χ_ℓ` of order dividing `g` on `ZMod p` (for `g ∣ p - 1`). -/
noncomputable def mulCharP (p g : ℕ) [Fact p.Prime] (ℓ : Fin g) (x : ZMod p) : ℂ :=
  if hx : x = 0 then 0
  else rootOfUnity g (ℓ.val * ((unitPowEquiv p).symm (Units.mk0 x hx)).val)

theorem mulCharP_zero (p g : ℕ) [Fact p.Prime] (ℓ : Fin g) :
    mulCharP p g ℓ 0 = 0 := by
  simp [mulCharP]

theorem mulCharP_norm {p g : ℕ} [Fact p.Prime] (ℓ : Fin g) {x : ZMod p} (hx : x ≠ 0) :
    ‖mulCharP p g ℓ x‖ = 1 := by
  simp only [mulCharP, hx, dite_false]
  exact rootOfUnity_norm _ _

theorem mulCharP_one {p g : ℕ} [Fact p.Prime] (ℓ : Fin g) :
    mulCharP p g ℓ 1 = 1 := by
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  simp only [mulCharP, h1, dite_false]
  have hu : Units.mk0 (1 : ZMod p) h1 = 1 := Units.ext rfl
  rw [hu, unitPowEquiv_one, mul_zero, rootOfUnity_zero]

theorem mulCharP_zero_idx {p g : ℕ} [Fact p.Prime] (hg : 0 < g) {x : ZMod p} (hx : x ≠ 0) :
    mulCharP p g ⟨0, hg⟩ x = 1 := by
  simp only [mulCharP, hx, dite_false, zero_mul, rootOfUnity_zero]

theorem mulCharP_mul {p g : ℕ} [Fact p.Prime] (hg : 0 < g) (hdvd : g ∣ p - 1)
    (ℓ : Fin g) (x y : ZMod p) :
    mulCharP p g ℓ (x * y) = mulCharP p g ℓ x * mulCharP p g ℓ y := by
  by_cases hx : x = 0
  · subst hx; simp [mulCharP_zero]
  by_cases hy : y = 0
  · subst hy; simp [mulCharP_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [mulCharP, hx, hy, hxy, dite_false]
  rw [← rootOfUnity_add, ← mul_add]
  apply rootOfUnity_modEq hg.ne'
  have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
  rw [hu]
  exact ((unitPowEquiv_mul_modEq p _ _).of_dvd hdvd).mul_left ℓ.val

theorem mulCharP_inv {p g : ℕ} [Fact p.Prime] (hg : 0 < g) (hdvd : g ∣ p - 1)
    (ℓ : Fin g) {x : ZMod p} (hx : x ≠ 0) :
    mulCharP p g ℓ x⁻¹ = star (mulCharP p g ℓ x) := by
  symm
  apply star_eq_inv_of_norm_one (mulCharP_norm ℓ hx)
  rw [← mulCharP_mul hg hdvd ℓ x x⁻¹, mul_inv_cancel₀ hx, mulCharP_one]

theorem mulCharP_star_eq {p g : ℕ} [Fact p.Prime] (hg : 0 < g) (ℓ : Fin g) (x : ZMod p) :
    star (mulCharP p g ℓ x) =
      mulCharP p g ⟨(g - ℓ.val) % g, Nat.mod_lt _ hg⟩ x := by
  by_cases hx : x = 0
  · subst hx; simp [mulCharP_zero]
  symm
  apply Eq.symm
  apply star_eq_inv_of_norm_one (mulCharP_norm ℓ hx)
  simp only [mulCharP, hx, dite_false]
  rw [← rootOfUnity_add, ← add_mul]
  apply (rootOfUnity_eq_one_iff hg.ne').2
  have h1 : ℓ.val + (g - ℓ.val) % g ≡ 0 [MOD g] := by
    have hmod : (g - ℓ.val) % g ≡ g - ℓ.val [MOD g] := Nat.mod_modEq _ _
    have hadd := (Nat.ModEq.refl ℓ.val).add hmod
    have hsum : ℓ.val + (g - ℓ.val) = g := Nat.add_sub_cancel' ℓ.isLt.le
    rw [hsum] at hadd
    exact hadd.trans (by simp [Nat.ModEq])
  exact dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp h1) _

theorem mulCharP_add_idx {p g : ℕ} [Fact p.Prime] (hg : 0 < g) (ℓ₁ ℓ₂ : Fin g) (x : ZMod p) :
    mulCharP p g ℓ₁ x * mulCharP p g ℓ₂ x =
      mulCharP p g ⟨(ℓ₁.val + ℓ₂.val) % g, Nat.mod_lt _ hg⟩ x := by
  by_cases hx : x = 0
  · subst hx; simp [mulCharP_zero]
  simp only [mulCharP, hx, dite_false]
  rw [← rootOfUnity_add, ← add_mul]
  apply rootOfUnity_modEq hg.ne'
  exact (Nat.mod_modEq _ _).symm.mul_right _

theorem sum_mulCharP_units {p g : ℕ} [Fact p.Prime] (hg : 0 < g) (hdvd : g ∣ p - 1) (ℓ : Fin g) :
    (∑ u : (ZMod p)ˣ, mulCharP p g ℓ (u : ZMod p)) =
      if ℓ.val = 0 then ((p - 1 : ℕ) : ℂ) else 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hsum : (∑ u : (ZMod p)ˣ, mulCharP p g ℓ (u : ZMod p)) =
      ∑ k : Fin (p - 1), rootOfUnity g (ℓ.val * k.val) := by
    refine Fintype.sum_equiv (unitPowEquiv p).symm _ _ fun u => ?_
    have hu : (u : ZMod p) ≠ 0 := u.ne_zero
    simp only [mulCharP, hu, dite_false]
    have hmk : Units.mk0 (u : ZMod p) hu = u := Units.ext rfl
    rw [hmk]
  rw [hsum]
  by_cases h0 : ℓ.val = 0
  · simp [h0, rootOfUnity_zero]
  · simp only [h0, ite_false]
    set ζ := rootOfUnity g ℓ.val
    have hζ_ne : ζ ≠ 1 := by
      intro h
      have hd := (rootOfUnity_eq_one_iff hg.ne').1 h
      have := Nat.eq_zero_of_dvd_of_lt hd ℓ.isLt
      exact h0 this
    set S : ℂ := ∑ k : Fin (p - 1), rootOfUnity g (ℓ.val * k.val)
    have hshift : ζ * S = S := by
      rw [Finset.mul_sum]
      let e : Fin (p - 1) ≃ Fin (p - 1) :=
        { toFun := fun k => ⟨(k.val + 1) % (p - 1), Nat.mod_lt _ hp1⟩
          invFun := fun k => ⟨(k.val + (p - 1 - 1)) % (p - 1), Nat.mod_lt _ hp1⟩
          left_inv := fun k => by
            apply Fin.ext; dsimp
            rw [Nat.mod_add_mod, show k.val + 1 + (p - 1 - 1) = k.val + (p - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          right_inv := fun k => by
            apply Fin.ext; dsimp
            rw [Nat.mod_add_mod, show k.val + (p - 1 - 1) + 1 = k.val + (p - 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
      refine Fintype.sum_equiv e _ _ fun k => ?_
      have hterm : ζ * rootOfUnity g (ℓ.val * k.val) = rootOfUnity g (ℓ.val * (k.val + 1)) := by
        rw [Nat.mul_add, mul_one, add_comm, rootOfUnity_add]
      rw [hterm]
      apply rootOfUnity_modEq hg.ne'
      exact ((Nat.mod_modEq (k.val + 1) (p - 1)).symm.of_dvd hdvd).mul_left ℓ.val
    have hsub : (ζ - 1) * S = 0 := by rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hζ_ne)

/-- Elementary Gauss sum `τ(χ_ℓ) = ∑_{x ∈ ZMod p} χ_ℓ(x) ψ(x)`. -/
noncomputable def gaussSumP (p g : ℕ) [Fact p.Prime] (ℓ : Fin g) : ℂ :=
  ∑ x : ZMod p, mulCharP p g ℓ x * addCharP p x

theorem gaussSumP_norm_sq {p g : ℕ} [Fact p.Prime] (hg : 0 < g) (hdvd : g ∣ p - 1)
    (ℓ : Fin g) (hℓ : ℓ.val ≠ 0) :
    ‖gaussSumP p g ℓ‖ ^ 2 = (p : ℝ) := by
  have hp : p.Prime := Fact.out
  -- Rewrite gaussSumP as a sum over (ZMod p)ˣ
  have hunit_sum : gaussSumP p g ℓ = ∑ u : (ZMod p)ˣ, mulCharP p g ℓ u * addCharP p u := by
    unfold gaussSumP
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), mulCharP_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun (x : ZMod p) (hx : x ∈ Finset.univ.erase 0) =>
        Units.mk0 x (mem_erase.mp hx).1) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x hx y hy hxy
      exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hxy
    · intro u _
      refine ⟨(u : ZMod p), mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩
    · intro x hx; rfl
  -- Compute τ * star τ = p in ℂ
  have hC : gaussSumP p g ℓ * star (gaussSumP p g ℓ) = (p : ℂ) := by
    rw [hunit_sum, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_mul, mul_comm (star (addCharP p _)), ← addCharP_neg]
    -- Reindex u ↦ w * v inside the inner sum
    have hreindex :
        (∑ u : (ZMod p)ˣ, ∑ v : (ZMod p)ˣ,
          mulCharP p g ℓ u * addCharP p u * (star (mulCharP p g ℓ v) * addCharP p (-(v : ZMod p)))) =
        ∑ w : (ZMod p)ˣ, mulCharP p g ℓ w *
          ∑ v : (ZMod p)ˣ, addCharP p ((v : ZMod p) * ((w : ZMod p) - 1)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ v : (ZMod p)ˣ,
          (∑ u : (ZMod p)ˣ,
            mulCharP p g ℓ u * addCharP p u * (star (mulCharP p g ℓ v) * addCharP p (-(v : ZMod p)))) =
          ∑ w : (ZMod p)ˣ, mulCharP p g ℓ w * addCharP p ((v : ZMod p) * ((w : ZMod p) - 1)) := by
        intro v
        refine Fintype.sum_equiv (Equiv.mulRight v⁻¹) _ _ fun u => ?_
        have hw : ((u * v⁻¹ : (ZMod p)ˣ) : ZMod p) = (u : ZMod p) * (v : ZMod p)⁻¹ := by
          rw [Units.val_mul, Units.val_inv_eq_inv_val]
        have hchi : mulCharP p g ℓ ((u * v⁻¹ : (ZMod p)ˣ) : ZMod p) =
            mulCharP p g ℓ u * star (mulCharP p g ℓ v) := by
          rw [hw, mulCharP_mul hg hdvd, mulCharP_inv hg hdvd ℓ v.ne_zero]
        have hpsi : addCharP p ((v : ZMod p) * (((u * v⁻¹ : (ZMod p)ˣ) : ZMod p) - 1)) =
            addCharP p u * addCharP p (-(v : ZMod p)) := by
          rw [← addCharP_add]
          congr 1
          rw [hw, mul_sub, mul_one, ← mul_assoc, mul_comm (v : ZMod p) (u : ZMod p),
            mul_assoc, mul_inv_cancel₀ v.ne_zero, mul_one, sub_eq_add_neg]
        change mulCharP p g ℓ u * addCharP p u *
            (star (mulCharP p g ℓ v) * addCharP p (-(v : ZMod p))) =
          mulCharP p g ℓ ((u * v⁻¹ : (ZMod p)ˣ) : ZMod p) *
            addCharP p ((v : ZMod p) * (((u * v⁻¹ : (ZMod p)ˣ) : ZMod p) - 1))
        rw [hchi, hpsi]
        ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
    rw [hreindex]
    -- Split off w = 1
    rw [← Finset.add_sum_erase _ _ (mem_univ (1 : (ZMod p)ˣ))]
    have hw1 : mulCharP p g ℓ (1 : (ZMod p)ˣ) *
        ∑ v : (ZMod p)ˣ, addCharP p ((v : ZMod p) * (((1 : (ZMod p)ˣ) : ZMod p) - 1)) =
        ((p - 1 : ℕ) : ℂ) := by
      have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      simp [mulCharP_one, addCharP_zero, hcard]
    have hrest : ∀ w ∈ Finset.univ.erase (1 : (ZMod p)ˣ),
        mulCharP p g ℓ w * ∑ v : (ZMod p)ˣ, addCharP p ((v : ZMod p) * ((w : ZMod p) - 1)) =
        -mulCharP p g ℓ w := by
      intro w hw
      have hwne : (w : ZMod p) - 1 ≠ 0 := by
        intro h
        apply (mem_erase.mp hw).1
        apply Units.ext
        exact sub_eq_zero.mp h
      have hsum_v : (∑ v : (ZMod p)ˣ, addCharP p ((v : ZMod p) * ((w : ZMod p) - 1))) = -1 := by
        have hall := sum_addCharP_mul (p := p) ((w : ZMod p) - 1)
        simp only [hwne, ite_false] at hall
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_mul, addCharP_zero] at hall
        have hbij : (∑ x ∈ Finset.univ.erase (0 : ZMod p), addCharP p (x * ((w : ZMod p) - 1))) =
            ∑ v : (ZMod p)ˣ, addCharP p ((v : ZMod p) * ((w : ZMod p) - 1)) := by
          refine Finset.sum_bij (fun x hx => Units.mk0 x (mem_erase.mp hx).1) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro x hx y hy hxy; exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hxy
          · intro u _; exact ⟨(u : ZMod p), mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩
          · intro x hx; rfl
        rw [hbij] at hall
        exact eq_neg_of_add_eq_zero_right hall
      rw [hsum_v, mul_neg_one]
    rw [hw1, Finset.sum_congr rfl hrest, Finset.sum_neg_distrib]
    have hsum_chi := sum_mulCharP_units (p := p) hg hdvd ℓ
    simp only [hℓ, ite_false] at hsum_chi
    rw [← Finset.add_sum_erase _ _ (mem_univ (1 : (ZMod p)ˣ)), Units.val_one, mulCharP_one] at hsum_chi
    have hrest_sum : (∑ x ∈ Finset.univ.erase (1 : (ZMod p)ˣ), mulCharP p g ℓ (x : ZMod p)) = -1 :=
      eq_neg_of_add_eq_zero_right hsum_chi
    rw [hrest_sum, neg_neg]
    have hp1 : 1 ≤ p := hp.pos
    rw [Nat.cast_sub hp1, Nat.cast_one, sub_add_cancel]
  have hnorm : ((‖gaussSumP p g ℓ‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) := by
    rw [← mul_star_eq_norm_sq, hC]
  exact_mod_cast hnorm

theorem gaussSumP_norm {p g : ℕ} [Fact p.Prime] (hg : 0 < g) (hdvd : g ∣ p - 1)
    (ℓ : Fin g) (hℓ : ℓ.val ≠ 0) :
    ‖gaussSumP p g ℓ‖ = Real.sqrt p := by
  have hsq := gaussSumP_norm_sq hg hdvd ℓ hℓ
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Fiber cardinality for the `r`-th power map on `(ZMod p)ˣ`:
`#{u ∈ (ZMod p)ˣ : u^r = v} = ∑_{ℓ ∈ Fin g} χ_ℓ(v)` where `g = gcd(r, p - 1)`. -/
theorem card_pow_fiber_units {p r : ℕ} [Fact p.Prime] (hr : 0 < r) (v : (ZMod p)ˣ) :
    ((Finset.univ.filter fun u : (ZMod p)ˣ => u ^ r = v).card : ℂ) =
      ∑ ℓ : Fin (Nat.gcd r (p - 1)), mulCharP p (Nat.gcd r (p - 1)) ℓ (v : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  set g := Nat.gcd r (p - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (p - 1) hr
  have hg_dvd_p1 : g ∣ p - 1 := Nat.gcd_dvd_right r (p - 1)
  have hg_dvd_r : g ∣ r := Nat.gcd_dvd_left r (p - 1)
  set m := (p - 1) / g
  have hgm : g * m = p - 1 := Nat.mul_div_cancel' hg_dvd_p1
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hp1 hg_dvd_p1) hg
  -- Evaluate the RHS using orthogonality of roots of unity
  have hRHS : (∑ ℓ : Fin g, mulCharP p g ℓ (v : ZMod p)) =
      if g ∣ ((unitPowEquiv p).symm v).val then (g : ℂ) else 0 := by
    have hterm : ∀ ℓ : Fin g,
        mulCharP p g ℓ (v : ZMod p) =
          rootOfUnity g (ℓ.val * ((unitPowEquiv p).symm v).val) := by
      intro ℓ
      simp only [mulCharP, v.ne_zero, dite_false]
      have hmk : Units.mk0 (v : ZMod p) v.ne_zero = v := Units.ext rfl
      rw [hmk]
    simp_rw [hterm]
    exact sum_rootOfUnity hg ((unitPowEquiv p).symm v).val
  rw [hRHS]
  -- Translate u^r = v into a linear congruence on Fin (p - 1)
  have hcard_eq : (Finset.univ.filter fun u : (ZMod p)ˣ => u ^ r = v).card =
      (Finset.univ.filter fun k : Fin (p - 1) =>
        r * k.val ≡ ((unitPowEquiv p).symm v).val [MOD p - 1]).card := by
    have hord : orderOf (unitGen p) = p - 1 := unitGen_orderOf p
    refine Finset.card_bij (fun u _ => (unitPowEquiv p).symm u) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have hpow : (unitGen p) ^ (r * ((unitPowEquiv p).symm u).val) =
          (unitGen p) ^ ((unitPowEquiv p).symm v).val := by
        rw [mul_comm, pow_mul, ← unitPowEquiv_apply, ← unitPowEquiv_apply,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, hu]
      have hmod := pow_eq_pow_iff_modEq.mp hpow
      rwa [hord] at hmod
    · intro u _ w _ h; exact (unitPowEquiv p).symm.injective h
    · intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      refine ⟨unitPowEquiv p k, ?_, (unitPowEquiv p).symm_apply_apply k⟩
      simp only [mem_filter, mem_univ, true_and]
      have hpow : (unitGen p) ^ (r * k.val) = (unitGen p) ^ ((unitPowEquiv p).symm v).val := by
        rw [pow_eq_pow_iff_modEq, hord]
        exact hk
      rw [mul_comm, pow_mul, ← unitPowEquiv_apply, ← unitPowEquiv_apply,
        Equiv.apply_symm_apply] at hpow
      exact hpow
  rw [hcard_eq]
  set b := ((unitPowEquiv p).symm v).val
  by_cases hgb : g ∣ b
  · simp only [hgb, ite_true]
    -- Show the filter has exact cardinality g:
    -- Since gcd(r/g, m) = 1, there is a unique base solution k0 < m to (r/g)*k ≡ b/g [MOD m],
    -- and the solutions in Fin (p - 1) are k0 + t * m for t ∈ Fin g.
    set r' := r / g
    set b' := b / g
    have hgr' : g * r' = r := Nat.mul_div_cancel' hg_dvd_r
    have hgb' : g * b' = b := Nat.mul_div_cancel' hgb
    have hcop : Nat.Coprime r' m := by
      have := Nat.coprime_div_gcd_div_gcd hg
      simpa [g, r', m] using this
    -- Find k0 : Fin m with r' * k0 ≡ b' [MOD m] via ZMod m
    have : NeZero m := ⟨hm_pos.ne'⟩
    let u_r : (ZMod m)ˣ := ZMod.unitOfCoprime r' hcop
    let k0_z : ZMod m := (u_r⁻¹ : (ZMod m)ˣ) * (b' : ZMod m)
    let k0 : ℕ := k0_z.val
    have hk0_lt : k0 < m := k0_z.val_lt
    have hk0_mod : r' * k0 ≡ b' [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have hcast : (k0 : ZMod m) = k0_z := ZMod.natCast_zmod_val k0_z
      have hur : (r' : ZMod m) = (u_r : ZMod m) := by simp [u_r, ZMod.coe_unitOfCoprime]
      rw [hcast, hur]
      simp [k0_z, ← mul_assoc]
    have hiff : ∀ n : ℕ,
        (r * n ≡ b [MOD p - 1]) ↔ n % m = k0 := by
      intro n
      have hcancel : (r * n ≡ b [MOD p - 1]) ↔ r' * n ≡ b' [MOD m] := by
        rw [← hgr', ← hgb', ← hgm, mul_assoc]
        exact Nat.ModEq.mul_left_cancel_iff' hg.ne'
      rw [hcancel]
      constructor
      · intro hn_mod
        have heq : r' * n ≡ r' * k0 [MOD m] := hn_mod.trans hk0_mod.symm
        have hkm : n ≡ k0 [MOD m] :=
          Nat.ModEq.cancel_left_of_coprime hcop.symm heq
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hk0_lt] using hkm
      · intro hmod
        have hkm : n ≡ k0 [MOD m] := by
          simpa [Nat.ModEq, Nat.mod_eq_of_lt hk0_lt] using hmod
        exact (hkm.mul_left r').trans hk0_mod
    -- Biject Fin g onto the filtered set via t ↦ k0 + t * m
    have hcard_g : (Finset.univ.filter fun k : Fin (p - 1) => r * k.val ≡ b [MOD p - 1]).card = g := by
      symm
      rw [← Fintype.card_fin g]
      refine Finset.card_bij (fun (t : Fin g) _ =>
        ⟨k0 + t.val * m, by
          have ht : t.val + 1 ≤ g := t.isLt
          have h1 : (t.val + 1) * m ≤ g * m := Nat.mul_le_mul_right m ht
          rw [add_mul, one_mul, hgm] at h1
          omega⟩) ?_ ?_ ?_
      · intro t _
        simp only [mem_filter, mem_univ, true_and]
        rw [hiff]
        simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk0_lt]
      · intro t₁ _ t₂ _ heq
        have hv : k0 + t₁.val * m = k0 + t₂.val * m := congrArg Fin.val heq
        have hmul : t₁.val * m = t₂.val * m := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm_pos hmul)
      · intro k hk
        simp only [mem_filter, mem_univ, true_and] at hk
        have hmod : k.val % m = k0 := (hiff k.val).1 hk
        have hlt_g : k.val / m < g := by
          rw [Nat.div_lt_iff_lt_mul hm_pos, hgm]
          exact k.isLt
        refine ⟨⟨k.val / m, hlt_g⟩, mem_univ _, ?_⟩
        apply Fin.ext
        dsimp
        have hdm := Nat.mod_add_div k.val m
        rw [hmod, mul_comm] at hdm
        exact hdm
    rw [hcard_g]
  · simp only [hgb, ite_false]
    have hempty : (Finset.univ.filter fun k : Fin (p - 1) => r * k.val ≡ b [MOD p - 1]) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hk
      have hgb_mod : r * k.val ≡ b [MOD g] := hk.of_dvd hg_dvd_p1
      have h0 : r * k.val ≡ 0 [MOD g] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hg_dvd_r k.val)
      exact hgb (Nat.modEq_zero_iff_dvd.mp (hgb_mod.symm.trans h0))
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Power-sum character expansion: for `m ≠ 0` in `ZMod p` and `r > 0`,
`∑_{x ∈ ZMod p} ψ(m x^r) = ∑_{ℓ ≠ 0} star(χ_ℓ(m)) τ(χ_ℓ)`. -/
theorem power_exp_sum_eq {p r : ℕ} [Fact p.Prime] (hr : 0 < r) {m : ZMod p} (hm : m ≠ 0) :
    (∑ x : ZMod p, addCharP p (m * x ^ r)) =
      ∑ ℓ ∈ Finset.univ.erase ⟨0, Nat.gcd_pos_of_pos_left (p - 1) hr⟩,
        star (mulCharP p (Nat.gcd r (p - 1)) ℓ m) *
          gaussSumP p (Nat.gcd r (p - 1)) ℓ := by
  have hp : p.Prime := Fact.out
  set g := Nat.gcd r (p - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (p - 1) hr
  have hdvd : g ∣ p - 1 := Nat.gcd_dvd_right r (p - 1)
  -- Separate x = 0 from x ∈ (ZMod p)ˣ
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_pow hr.ne', mul_zero, addCharP_zero]
  have hunit : (∑ x ∈ Finset.univ.erase (0 : ZMod p), addCharP p (m * x ^ r)) =
      ∑ u : (ZMod p)ˣ, addCharP p (m * ((u ^ r : (ZMod p)ˣ) : ZMod p)) := by
    refine Finset.sum_bij (fun x hx => Units.mk0 x (mem_erase.mp hx).1) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x hx y hy hxy; exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hxy
    · intro u _; exact ⟨(u : ZMod p), mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩
    · intro x hx; simp
  rw [hunit]
  -- Group u by v = u ^ r
  have hfiber : (∑ u : (ZMod p)ˣ, addCharP p (m * ((u ^ r : (ZMod p)ˣ) : ZMod p))) =
      ∑ v : (ZMod p)ˣ,
        ((Finset.univ.filter fun u : (ZMod p)ˣ => u ^ r = v).card : ℂ) *
          addCharP p (m * (v : ZMod p)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : (ZMod p)ˣ => u ^ r)
      (t := Finset.univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hconst : ∀ u ∈ Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ r = v),
        addCharP p (m * ((u ^ r : (ZMod p)ˣ) : ZMod p)) = addCharP p (m * (v : ZMod p)) := by
      intro u hu; rw [(mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hfiber]
  simp_rw [card_pow_fiber_units hr, Finset.sum_mul]
  rw [Finset.sum_comm]
  -- Separate ℓ = 0 (cancels the leading 1) from ℓ ≠ 0
  rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, hg⟩ : Fin g))]
  have h0_sum : (∑ v : (ZMod p)ˣ, mulCharP p g ⟨0, hg⟩ (v : ZMod p) *
      addCharP p (m * (v : ZMod p))) = -1 := by
    have h1 : ∀ v : (ZMod p)ˣ,
        mulCharP p g ⟨0, hg⟩ (v : ZMod p) * addCharP p (m * (v : ZMod p)) =
          addCharP p ((v : ZMod p) * m) := by
      intro v; rw [mulCharP_zero_idx hg v.ne_zero, one_mul, mul_comm]
    simp_rw [h1]
    have hall := sum_addCharP_mul (p := p) m
    simp only [hm, ite_false] at hall
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_mul, addCharP_zero] at hall
    have hbij : (∑ x ∈ Finset.univ.erase (0 : ZMod p), addCharP p (x * m)) =
        ∑ v : (ZMod p)ˣ, addCharP p ((v : ZMod p) * m) := by
      refine Finset.sum_bij (fun x hx => Units.mk0 x (mem_erase.mp hx).1) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro x hx y hy hxy; exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hxy
      · intro u _; exact ⟨(u : ZMod p), mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩
      · intro x hx; rfl
    rw [hbij] at hall
    exact eq_neg_of_add_eq_zero_right hall
  rw [h0_sum, ← add_assoc, add_neg_cancel, zero_add]
  -- For each ℓ ≠ 0, substitute y = m * v
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  unfold gaussSumP
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), mulCharP_zero, zero_mul, zero_add,
    Finset.mul_sum]
  let mu : (ZMod p)ˣ := Units.mk0 m hm
  have hunit_y : (∑ x ∈ Finset.univ.erase (0 : ZMod p),
      star (mulCharP p g ℓ m) * (mulCharP p g ℓ x * addCharP p x)) =
      ∑ y : (ZMod p)ˣ, star (mulCharP p g ℓ m) * (mulCharP p g ℓ y * addCharP p y) := by
    refine Finset.sum_bij (fun x hx => Units.mk0 x (mem_erase.mp hx).1) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro x hx y hy hxy; exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hxy
    · intro u _; exact ⟨(u : ZMod p), mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩
    · intro x hx; rfl
  rw [hunit_y]
  refine Fintype.sum_equiv (Equiv.mulLeft mu) _ _ fun v => ?_
  change mulCharP p g ℓ v * addCharP p (m * v) =
    star (mulCharP p g ℓ m) * (mulCharP p g ℓ (m * v) * addCharP p (m * v))
  rw [mulCharP_mul hg hdvd, ← mul_assoc, ← mul_assoc]
  have hnorm1 : star (mulCharP p g ℓ m) * mulCharP p g ℓ m = 1 := by
    rw [mul_comm, mul_star_eq_norm_sq, mulCharP_norm ℓ hm]
    norm_num
  rw [hnorm1, one_mul]

/-- Fourier inversion formula for `solCount r d a p`:
`p * solCount r d a p - p^r = ∑_{t ∈ (ZMod p)ˣ} ψ(-t a) ∏_j ∑_x ψ(t d_j x^r)`. -/
theorem fourier_solCount_prime {p r : ℕ} [Fact p.Prime] (d : Fin r → ℕ) (a : ℕ) :
    (p : ℂ) * (solCount r d a p : ℂ) - (p : ℂ) ^ r =
      ∑ t : (ZMod p)ˣ, addCharP p (-((t : ZMod p) * (a : ZMod p))) *
        ∏ j : Fin r, ∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r) := by
  have hp : p.Prime := Fact.out
  rw [solCount_eq_zmod]
  -- Evaluate ∑_{x : Fin r → ZMod p} ∑_{t : ZMod p} ψ(t * (∑ d_j x_j^r - a)) in two ways
  have hLHS :
      (∑ x : Fin r → ZMod p, ∑ t : ZMod p,
        addCharP p (t * ((∑ j : Fin r, (d j : ZMod p) * x j ^ r) - (a : ZMod p)))) =
      (p : ℂ) * ((Finset.univ.filter fun x : Fin r → ZMod p =>
        (∑ j, (d j : ZMod p) * x j ^ r) = (a : ZMod p)).card : ℂ) := by
    have hinner : ∀ x : Fin r → ZMod p,
        (∑ t : ZMod p,
          addCharP p (t * ((∑ j : Fin r, (d j : ZMod p) * x j ^ r) - (a : ZMod p)))) =
        if (∑ j : Fin r, (d j : ZMod p) * x j ^ r) = (a : ZMod p) then (p : ℂ) else 0 := by
      intro x
      simp [sum_addCharP_mul, sub_eq_zero]
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hRHS :
      (∑ x : Fin r → ZMod p, ∑ t : ZMod p,
        addCharP p (t * ((∑ j : Fin r, (d j : ZMod p) * x j ^ r) - (a : ZMod p)))) =
      ∑ t : ZMod p, addCharP p (-(t * (a : ZMod p))) *
        ∏ j : Fin r, ∑ x : ZMod p, addCharP p (t * (d j : ZMod p) * x ^ r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hfactor : ∀ x : Fin r → ZMod p,
        addCharP p (t * ((∑ j : Fin r, (d j : ZMod p) * x j ^ r) - (a : ZMod p))) =
        addCharP p (-(t * (a : ZMod p))) *
          ∏ j : Fin r, addCharP p (t * (d j : ZMod p) * x j ^ r) := by
      intro x
      rw [mul_sub, sub_eq_add_neg, addCharP_add, mul_comm (addCharP p _), Finset.mul_sum]
      congr 1
      -- addCharP p (∑ j, f j) = ∏ j, addCharP p (f j)
      have hprod : ∀ (S : Finset (Fin r)) (f : Fin r → ZMod p),
          addCharP p (∑ j ∈ S, f j) = ∏ j ∈ S, addCharP p (f j) := by
        intro S f
        classical
        induction S using Finset.induction_on with
        | empty => simp [addCharP_zero]
        | @insert j S hj ih =>
          rw [Finset.sum_insert hj, Finset.prod_insert hj, addCharP_add, ih]
      simpa [mul_assoc] using hprod Finset.univ (fun j => t * (d j : ZMod p) * x j ^ r)
    simp_rw [hfactor]
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.prod_sum]
  have heq : (p : ℂ) * ((Finset.univ.filter fun x : Fin r → ZMod p =>
      (∑ j, (d j : ZMod p) * x j ^ r) = (a : ZMod p)).card : ℂ) =
      ∑ t : ZMod p, addCharP p (-(t * (a : ZMod p))) *
        ∏ j : Fin r, ∑ x : ZMod p, addCharP p (t * (d j : ZMod p) * x ^ r) :=
    hLHS.symm.trans hRHS
  rw [heq, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
  have ht0 : addCharP p (-((0 : ZMod p) * (a : ZMod p))) *
      ∏ j : Fin r, (∑ x : ZMod p, addCharP p ((0 : ZMod p) * (d j : ZMod p) * x ^ r)) =
      (p : ℂ) ^ r := by
    simp [addCharP_zero, ZMod.card]
  rw [ht0, add_sub_cancel_left]
  refine Finset.sum_bij (fun t ht => Units.mk0 t (mem_erase.mp ht).1) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro x hx y hy hxy; exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hxy
  · intro u _; exact ⟨(u : ZMod p), mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩
  · intro t ht; rfl

/-- General-`a` large-prime character bound on `solCount r d a p`.
Let `s` be the number of coordinates with `p ∤ d j` and `z = r - s`. Then
`|solCount r d a p - p^(r-1)| ≤ (r - 1)^s * p^z * (√p)^s`. -/
theorem solCount_prime_error_general {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (d : Fin r → ℕ) (a : ℕ) :
    let S := Finset.univ.filter fun j : Fin r => (d j : ZMod p) ≠ 0
    |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| ≤
      ((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ S.card := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  set S := Finset.univ.filter fun j : Fin r => (d j : ZMod p) ≠ 0
  set g := Nat.gcd r (p - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (p - 1) hr
  have hdvd : g ∣ p - 1 := Nat.gcd_dvd_right r (p - 1)
  have hg_le_r : g ≤ r := Nat.gcd_le_left (p - 1) hr
  -- Bound the norm of each term t ∈ (ZMod p)ˣ
  have hterm : ∀ t : (ZMod p)ˣ,
      ‖addCharP p (-((t : ZMod p) * (a : ZMod p))) *
        ∏ j : Fin r, ∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)‖ ≤
      ((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ S.card := by
    intro t
    rw [norm_mul, addCharP_norm, one_mul, norm_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r => (d j : ZMod p) ≠ 0)]
    have hact : (∏ j ∈ S, ‖∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)‖) ≤
        ((r - 1 : ℕ) : ℝ) ^ S.card * (Real.sqrt p) ^ S.card := by
      rw [← mul_pow]
      calc
        (∏ j ∈ S, ‖∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)‖)
            ≤ ∏ _j ∈ S, (((r - 1 : ℕ) : ℝ) * Real.sqrt p) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
          have hdj : (d j : ZMod p) ≠ 0 := (mem_filter.mp hj).2
          have htd : (t : ZMod p) * (d j : ZMod p) ≠ 0 := mul_ne_zero t.ne_zero hdj
          rw [power_exp_sum_eq hr htd]
          calc
            ‖∑ ℓ ∈ Finset.univ.erase (⟨0, hg⟩ : Fin g),
                star (mulCharP p g ℓ ((t : ZMod p) * (d j : ZMod p))) * gaussSumP p g ℓ‖
                ≤ ∑ ℓ ∈ Finset.univ.erase (⟨0, hg⟩ : Fin g),
                    ‖star (mulCharP p g ℓ ((t : ZMod p) * (d j : ZMod p))) * gaussSumP p g ℓ‖ :=
                  norm_sum_le _ _
            _ = ∑ ℓ ∈ Finset.univ.erase (⟨0, hg⟩ : Fin g), Real.sqrt p := by
                  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
                  have hℓ0 : ℓ.val ≠ 0 := fun h => (mem_erase.mp hℓ).1 (Fin.ext h)
                  rw [norm_mul, norm_star, mulCharP_norm ℓ htd, one_mul,
                    gaussSumP_norm hg hdvd ℓ hℓ0]
            _ = ((g - 1 : ℕ) : ℝ) * Real.sqrt p := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _),
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ((r - 1 : ℕ) : ℝ) * Real.sqrt p := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
                  exact_mod_cast Nat.sub_le_sub_right hg_le_r 1
        _ = _ := by rw [Finset.prod_const]
    have hinact : (∏ j ∈ Finset.univ.filter (fun j : Fin r => ¬ (d j : ZMod p) ≠ 0),
        ‖∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)‖) =
        (p : ℝ) ^ (r - S.card) := by
      have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin r => ¬ (d j : ZMod p) ≠ 0),
          ‖∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)‖ = (p : ℝ) := by
        intro j hj
        have hdj : (d j : ZMod p) = 0 := not_not.mp (mem_filter.mp hj).2
        simp [hdj, addCharP_zero, ZMod.card]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      congr 1
      have hsum_card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
        (p := fun j : Fin r => (d j : ZMod p) ≠ 0)
      rw [Finset.card_univ, Fintype.card_fin] at hsum_card
      change S.card + _ = r at hsum_card
      omega
    rw [hinact]
    calc
      (∏ j ∈ S, ‖∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)‖) *
          (p : ℝ) ^ (r - S.card)
          ≤ (((r - 1 : ℕ) : ℝ) ^ S.card * (Real.sqrt p) ^ S.card) * (p : ℝ) ^ (r - S.card) :=
        mul_le_mul_of_nonneg_right hact (by positivity)
      _ = ((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ S.card := by ring
  have htotal : ‖(p : ℂ) * (solCount r d a p : ℂ) - (p : ℂ) ^ r‖ ≤
      (p : ℝ) * (((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ S.card) := by
    rw [fourier_solCount_prime]
    calc
      _ ≤ ∑ t : (ZMod p)ˣ,
            ‖addCharP p (-((t : ZMod p) * (a : ZMod p))) *
              ∏ j : Fin r, ∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _t : (ZMod p)ˣ,
            (((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ S.card) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = ((p - 1 : ℕ) : ℝ) *
            (((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ S.card) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
            Nat.totient_prime hp, nsmul_eq_mul]
      _ ≤ (p : ℝ) *
            (((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ S.card) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.sub_le p 1
  have hcast : ‖(p : ℂ) * (solCount r d a p : ℂ) - (p : ℂ) ^ r‖ =
      (p : ℝ) * |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| := by
    have hpow : (p : ℂ) ^ r = (p : ℂ) * (p : ℂ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [hpow, ← mul_sub, norm_mul, Complex.norm_natCast]
    congr 1
    have hreal : ((solCount r d a p : ℂ) - (p : ℂ) ^ (r - 1)) =
        (((solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  rw [hcast] at htotal
  exact le_of_mul_le_mul_left htotal hp_pos

/-- Improved nonzero-`a` large-prime character bound on `solCount r d a p`:
when `¬ p ∣ a`, `p * |solCount r d a p - p^(r-1)| ≤ (r - 1)^s * p^z * (√p)^(s + 1)`. -/
theorem solCount_prime_error_nonzero {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (d : Fin r → ℕ) {a : ℕ} (ha : ¬ p ∣ a) :
    let S := Finset.univ.filter fun j : Fin r => (d j : ZMod p) ≠ 0
    (p : ℝ) * |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| ≤
      ((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ (S.card + 1) := by
  have hp : p.Prime := Fact.out
  set S := Finset.univ.filter fun j : Fin r => (d j : ZMod p) ≠ 0
  set g := Nat.gcd r (p - 1)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left (p - 1) hr
  have hdvd : g ∣ p - 1 := Nat.gcd_dvd_right r (p - 1)
  have hg_le_r : g ≤ r := Nat.gcd_le_left (p - 1) hr
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h
    exact ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hneg_a : -(a : ZMod p) ≠ 0 := neg_ne_zero.mpr ha_ne
  set L : Finset (Fin g) := Finset.univ.erase ⟨0, hg⟩
  -- Rewrite the Fourier sum by expanding the product over active coordinates j ∈ S
  have hexpand :
      (∑ t : (ZMod p)ˣ, addCharP p (-((t : ZMod p) * (a : ZMod p))) *
        ∏ j : Fin r, ∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)) =
      (p : ℂ) ^ (r - S.card) *
        ∑ ℓ ∈ Fintype.piFinset (fun _ : S => L),
          (∏ j : S, star (mulCharP p g (ℓ j) (d j.val : ZMod p)) * gaussSumP p g (ℓ j)) *
          (∑ t : (ZMod p)ˣ, addCharP p (-((t : ZMod p) * (a : ZMod p))) *
            ∏ j : S, star (mulCharP p g (ℓ j) (t : ZMod p))) := by
    have hsplit : ∀ t : (ZMod p)ˣ,
        (∏ j : Fin r, ∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)) =
        (p : ℂ) ^ (r - S.card) *
          ∑ ℓ ∈ Fintype.piFinset (fun _ : S => L),
            (∏ j : S, star (mulCharP p g (ℓ j) (d j.val : ZMod p)) * gaussSumP p g (ℓ j)) *
            (∏ j : S, star (mulCharP p g (ℓ j) (t : ZMod p))) := by
      intro t
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r => (d j : ZMod p) ≠ 0)]
      have hinact : (∏ j ∈ Finset.univ.filter (fun j : Fin r => ¬ (d j : ZMod p) ≠ 0),
          ∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)) =
          (p : ℂ) ^ (r - S.card) := by
        have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin r => ¬ (d j : ZMod p) ≠ 0),
            (∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j : ZMod p) * x ^ r)) = (p : ℂ) := by
          intro j hj
          have hdj : (d j : ZMod p) = 0 := not_not.mp (mem_filter.mp hj).2
          simp [hdj, addCharP_zero, ZMod.card]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        congr 1
        have hsum_card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
          (p := fun j : Fin r => (d j : ZMod p) ≠ 0)
        rw [Finset.card_univ, Fintype.card_fin] at hsum_card
        change S.card + _ = r at hsum_card
        omega
      rw [hinact, mul_comm]
      congr 1
      -- Convert product over S into product over subtype S and expand via Finset.prod_sum
      rw [← Finset.prod_attach S]
      have hact_eq : (∏ j ∈ S.attach,
            ∑ x : ZMod p, addCharP p ((t : ZMod p) * (d j.val : ZMod p) * x ^ r)) =
          ∏ j : S, ∑ ℓ ∈ L,
            (star (mulCharP p g ℓ (d j.val : ZMod p)) * gaussSumP p g ℓ) *
              star (mulCharP p g ℓ (t : ZMod p)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        have hdj : (d j.val : ZMod p) ≠ 0 := (mem_filter.mp j.property).2
        have htd : (t : ZMod p) * (d j.val : ZMod p) ≠ 0 := mul_ne_zero t.ne_zero hdj
        rw [power_exp_sum_eq hr htd]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [mulCharP_mul hg hdvd, star_mul]
        ring
      rw [hact_eq, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [hsplit]
    have hstep1 :
        (∑ t : (ZMod p)ˣ, addCharP p (-((t : ZMod p) * (a : ZMod p))) *
          ((p : ℂ) ^ (r - S.card) *
            ∑ ℓ ∈ Fintype.piFinset (fun _ : S => L),
              (∏ j : S, star (mulCharP p g (ℓ j) (d j.val : ZMod p)) * gaussSumP p g (ℓ j)) *
              (∏ j : S, star (mulCharP p g (ℓ j) (t : ZMod p))))) =
        (p : ℂ) ^ (r - S.card) *
          ∑ t : (ZMod p)ˣ, ∑ ℓ ∈ Fintype.piFinset (fun _ : S => L),
            (∏ j : S, star (mulCharP p g (ℓ j) (d j.val : ZMod p)) * gaussSumP p g (ℓ j)) *
            (addCharP p (-((t : ZMod p) * (a : ZMod p))) *
              ∏ j : S, star (mulCharP p g (ℓ j) (t : ZMod p))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← mul_assoc, mul_comm (addCharP p (-((t : ZMod p) * (a : ZMod p)))), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    rw [hstep1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← Finset.mul_sum]
  -- Bound the inner twisted sum over t : (ZMod p)ˣ by √p for any character tuple ℓ
  have hinner_bound : ∀ ℓ : S → Fin g,
      ‖∑ t : (ZMod p)ˣ, addCharP p (-((t : ZMod p) * (a : ZMod p))) *
        ∏ j : S, star (mulCharP p g (ℓ j) (t : ZMod p))‖ ≤ Real.sqrt p := by
    intro ℓ
    -- Collapse ∏_{j : S} star (χ_{ℓ j} t) into a single character χ_m t
    have hcollapse : ∃ m : Fin g, ∀ t : (ZMod p)ˣ,
        (∏ j : S, star (mulCharP p g (ℓ j) (t : ZMod p))) = mulCharP p g m (t : ZMod p) := by
      have haux : ∀ (T : Finset S), ∃ m : Fin g, ∀ t : (ZMod p)ˣ,
          (∏ j ∈ T, star (mulCharP p g (ℓ j) (t : ZMod p))) = mulCharP p g m (t : ZMod p) := by
        intro T
        classical
        induction T using Finset.induction_on with
        | empty =>
          exact ⟨⟨0, hg⟩, fun t => by simp [mulCharP_zero_idx hg t.ne_zero]⟩
        | @insert j T hj ih =>
          obtain ⟨m0, hm0⟩ := ih
          refine ⟨⟨(((g - (ℓ j).val) % g) + m0.val) % g, Nat.mod_lt _ hg⟩, fun t => ?_⟩
          rw [Finset.prod_insert hj, hm0 t, mulCharP_star_eq hg, mulCharP_add_idx hg]
      exact haux Finset.univ
    obtain ⟨m, hm⟩ := hcollapse
    simp_rw [hm]
    -- Substitute u = (-a) * t on (ZMod p)ˣ
    let neg_au : (ZMod p)ˣ := Units.mk0 (-(a : ZMod p)) hneg_a
    have hsubst :
        (∑ t : (ZMod p)ˣ, addCharP p (-((t : ZMod p) * (a : ZMod p))) *
          mulCharP p g m (t : ZMod p)) =
        star (mulCharP p g m (-(a : ZMod p))) *
          ∑ u : (ZMod p)ˣ, mulCharP p g m (u : ZMod p) * addCharP p (u : ZMod p) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft neg_au) _ _ fun t => ?_
      have harg : -((t : ZMod p) * (a : ZMod p)) = (-(a : ZMod p)) * (t : ZMod p) := by ring
      change addCharP p (-((t : ZMod p) * (a : ZMod p))) * mulCharP p g m t =
        star (mulCharP p g m (-(a : ZMod p))) *
          (mulCharP p g m (-(a : ZMod p) * t) * addCharP p (-(a : ZMod p) * t))
      rw [harg, mulCharP_mul hg hdvd, ← mul_assoc, ← mul_assoc]
      have hnorm1 : star (mulCharP p g m (-(a : ZMod p))) * mulCharP p g m (-(a : ZMod p)) = 1 := by
        rw [mul_comm, mul_star_eq_norm_sq, mulCharP_norm m hneg_a]
        norm_num
      rw [hnorm1, one_mul, mul_comm]
    rw [hsubst, norm_mul, norm_star, mulCharP_norm m hneg_a, one_mul]
    by_cases hm0 : m.val = 0
    · -- Trivial character: sum over units is -1, norm is 1 ≤ √p
      have hm_eq : m = ⟨0, hg⟩ := Fin.ext hm0
      rw [hm_eq]
      have hsum_neg1 : (∑ u : (ZMod p)ˣ, mulCharP p g ⟨0, hg⟩ (u : ZMod p) *
          addCharP p (u : ZMod p)) = -1 := by
        have h1 : ∀ u : (ZMod p)ˣ,
            mulCharP p g ⟨0, hg⟩ (u : ZMod p) * addCharP p (u : ZMod p) =
              addCharP p ((u : ZMod p) * 1) := by
          intro u; rw [mulCharP_zero_idx hg u.ne_zero, one_mul, mul_one]
        simp_rw [h1]
        have hall := sum_addCharP_mul (p := p) (1 : ZMod p)
        simp only [one_ne_zero, ite_false] at hall
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_mul, addCharP_zero] at hall
        have hbij : (∑ x ∈ Finset.univ.erase (0 : ZMod p), addCharP p (x * 1)) =
            ∑ u : (ZMod p)ˣ, addCharP p ((u : ZMod p) * 1) := by
          refine Finset.sum_bij (fun x hx => Units.mk0 x (mem_erase.mp hx).1) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro x hx y hy hxy; exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hxy
          · intro u _; exact ⟨(u : ZMod p), mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩
          · intro x hx; rfl
        rw [hbij] at hall
        exact eq_neg_of_add_eq_zero_right hall
      rw [hsum_neg1, norm_neg, norm_one]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hp1
    · -- Nontrivial character: exact Gauss sum with norm √p
      have hgauss : (∑ u : (ZMod p)ˣ, mulCharP p g m (u : ZMod p) * addCharP p (u : ZMod p)) =
          gaussSumP p g m := by
        unfold gaussSumP
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), mulCharP_zero, zero_mul, zero_add]
        symm
        refine Finset.sum_bij (fun x hx => Units.mk0 x (mem_erase.mp hx).1) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro x hx y hy hxy; exact congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hxy
        · intro u _; exact ⟨(u : ZMod p), mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩, Units.ext rfl⟩
        · intro x hx; rfl
      rw [hgauss, gaussSumP_norm hg hdvd m hm0]
  -- Assemble the full norm bound
  have hcast : ‖(p : ℂ) * (solCount r d a p : ℂ) - (p : ℂ) ^ r‖ =
      (p : ℝ) * |(solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1)| := by
    have hpow : (p : ℂ) ^ r = (p : ℂ) * (p : ℂ) ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    rw [hpow, ← mul_sub, norm_mul, Complex.norm_natCast]
    congr 1
    have hreal : ((solCount r d a p : ℂ) - (p : ℂ) ^ (r - 1)) =
        (((solCount r d a p : ℝ) - (p : ℝ) ^ (r - 1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
  rw [← hcast, fourier_solCount_prime, hexpand, norm_mul, norm_pow, Complex.norm_natCast]
  calc
    (p : ℝ) ^ (r - S.card) *
        ‖∑ ℓ ∈ Fintype.piFinset (fun _ : S => L),
          (∏ j : S, star (mulCharP p g (ℓ j) (d j.val : ZMod p)) * gaussSumP p g (ℓ j)) *
          (∑ t : (ZMod p)ˣ, addCharP p (-((t : ZMod p) * (a : ZMod p))) *
            ∏ j : S, star (mulCharP p g (ℓ j) (t : ZMod p)))‖
        ≤ (p : ℝ) ^ (r - S.card) *
          ∑ ℓ ∈ Fintype.piFinset (fun _ : S => L),
            ‖(∏ j : S, star (mulCharP p g (ℓ j) (d j.val : ZMod p)) * gaussSumP p g (ℓ j)) *
            (∑ t : (ZMod p)ˣ, addCharP p (-((t : ZMod p) * (a : ZMod p))) *
              ∏ j : S, star (mulCharP p g (ℓ j) (t : ZMod p)))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (p : ℝ) ^ (r - S.card) *
          ∑ _ℓ ∈ Fintype.piFinset (fun _ : S => L), ((Real.sqrt p) ^ S.card * Real.sqrt p) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ hℓ => ?_) (by positivity)
        rw [norm_mul, norm_prod]
        have hprod : (∏ j : S, ‖star (mulCharP p g (ℓ j) (d j.val : ZMod p)) *
            gaussSumP p g (ℓ j)‖) = (Real.sqrt p) ^ S.card := by
          have hterm : ∀ j : S, ‖star (mulCharP p g (ℓ j) (d j.val : ZMod p)) *
              gaussSumP p g (ℓ j)‖ = Real.sqrt p := by
            intro j
            have hdj : (d j.val : ZMod p) ≠ 0 := (mem_filter.mp j.property).2
            have hℓj : ℓ j ∈ L := Fintype.mem_piFinset.mp hℓ j
            have hℓ0 : (ℓ j).val ≠ 0 := fun h => (mem_erase.mp hℓj).1 (Fin.ext h)
            rw [norm_mul, norm_star, mulCharP_norm (ℓ j) hdj, one_mul,
              gaussSumP_norm hg hdvd (ℓ j) hℓ0]
          rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_const, Finset.card_univ,
            Fintype.card_coe]
        rw [hprod]
        exact mul_le_mul_of_nonneg_left (hinner_bound ℓ) (by positivity)
    _ = (p : ℝ) ^ (r - S.card) *
          (((g - 1 : ℕ) : ℝ) ^ S.card * (Real.sqrt p) ^ (S.card + 1)) := by
        rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_coe, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, pow_succ]
    _ ≤ ((r - 1 : ℕ) : ℝ) ^ S.card * (p : ℝ) ^ (r - S.card) * (Real.sqrt p) ^ (S.card + 1) := by
        have hpow : ((g - 1 : ℕ) : ℝ) ^ S.card ≤ ((r - 1 : ℕ) : ℝ) ^ S.card :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le_sub_right hg_le_r 1) _
        have hmul : (p : ℝ) ^ (r - S.card) *
            (((g - 1 : ℕ) : ℝ) ^ S.card * (Real.sqrt p) ^ (S.card + 1)) ≤
            (p : ℝ) ^ (r - S.card) *
            (((r - 1 : ℕ) : ℝ) ^ S.card * (Real.sqrt p) ^ (S.card + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
        linarith

end Erdos940
