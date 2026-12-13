import MathProofs.Erdos902.PaleyRepair.Model
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Multiplier automorphisms of `T = P₆₇ − 66`

For a nonzero square `s` of `ZMod 67`, the map `z ↦ s (z + 1) - 1` fixes the deleted vertex
`-1 = 66` and multiplies every difference by `s`; hence it is an automorphism of the Paley
tournament that preserves `A = N⁺(66)` (`mulAuto`). These 33 automorphisms are transitive on
`A` and on `B = V \ A`: every vertex `w` is the image of `base w`, which is `0` if `w ∈ A` and
`1` otherwise (`exists_auto`). The algebra is proved in the field `ZMod 67`; the only finite
check is that a nonsquare times `2⁻¹ = 34` is a square.
-/

namespace PaleyRepair

instance fact_prime_67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- The multiplier `z ↦ s (z + 1) - 1` of `ZMod 67`. -/
def mulMap (s z : ZMod 67) : ZMod 67 := s * (z + 1) - 1

theorem mulMap_inv_mulMap {s : ZMod 67} (hs : s ≠ 0) (z : ZMod 67) :
    mulMap s⁻¹ (mulMap s z) = z := by
  unfold mulMap
  rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ hs, one_mul, add_sub_cancel_right]

theorem neg_one_eq_66 : (-1 : ZMod 67) = 66 := by decide

theorem mulMap_eq_66_iff {s : ZMod 67} (hs : s ≠ 0) (z : ZMod 67) :
    mulMap s z = 66 ↔ z = 66 := by
  unfold mulMap
  rw [← neg_one_eq_66, sub_eq_iff_eq_add, neg_add_cancel, mul_eq_zero, or_iff_right hs,
    add_eq_zero_iff_eq_neg]

theorem mulMap_66 (s : ZMod 67) : mulMap s 66 = 66 := by
  unfold mulMap
  rw [← neg_one_eq_66, neg_add_cancel, mul_zero, zero_sub]

/-- A nonzero square multiplier is an automorphism of the Paley tournament. -/
theorem paley_mulMap {s : ZMod 67} (hs : s ≠ 0) (hsq : IsSquare s) (x y : ZMod 67) :
    paley (mulMap s x) (mulMap s y) ↔ paley x y := by
  have hd : mulMap s y - mulMap s x = s * (y - x) := by unfold mulMap; ring
  have hne : mulMap s x ≠ mulMap s y ↔ x ≠ y := by
    constructor
    · intro h hxy
      exact h (by rw [hxy])
    · intro h hxy
      apply h
      have := congrArg (mulMap s⁻¹) hxy
      rwa [mulMap_inv_mulMap hs, mulMap_inv_mulMap hs] at this
  unfold paley
  rw [hd, hne]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have : y - x = s⁻¹ * (s * (y - x)) := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    rw [this]
    exact hsq.inv.mul h2
  · rintro ⟨h1, h2⟩
    exact ⟨h1, hsq.mul h2⟩

/-! ## The multipliers as permutations of `V` -/

theorem emb_ne_66 (x : V) : emb x ≠ 66 := by
  intro h
  have := congrArg ZMod.val h
  rw [emb_val] at this
  have h66 : (66 : ZMod 67).val = 66 := rfl
  rw [h66] at this
  exact absurd x.isLt (by omega)

/-- The vertex of `V` with residue `z ≠ 66`. -/
def ofZ (z : ZMod 67) (h : z ≠ 66) : V :=
  ⟨z.val, by
    have hlt := ZMod.val_lt z
    have hne : z.val ≠ 66 := fun h' => h (ZMod.val_injective 67 (by rw [h']; rfl))
    omega⟩

theorem emb_ofZ (z : ZMod 67) (h : z ≠ 66) : emb (ofZ z h) = z := by
  unfold emb ofZ
  exact ZMod.natCast_zmod_val z

/-- The multiplier `z ↦ s (z + 1) - 1` acting on `V`. -/
def mulV (s : ZMod 67) (hs : s ≠ 0) (x : V) : V :=
  ofZ (mulMap s (emb x)) fun h => emb_ne_66 x ((mulMap_eq_66_iff hs _).1 h)

theorem emb_mulV {s : ZMod 67} (hs : s ≠ 0) (x : V) : emb (mulV s hs x) = mulMap s (emb x) :=
  emb_ofZ _ _

/-- The multiplier as a permutation of `V`. -/
def mulPerm (s : ZMod 67) (hs : s ≠ 0) : Equiv.Perm V where
  toFun := mulV s hs
  invFun := mulV s⁻¹ (inv_ne_zero hs)
  left_inv x := emb_injective (by rw [emb_mulV, emb_mulV, mulMap_inv_mulMap hs])
  right_inv x := emb_injective (by
    rw [emb_mulV, emb_mulV]
    have := mulMap_inv_mulMap (inv_ne_zero hs) (emb x)
    rwa [inv_inv] at this)

/-- An automorphism of `T` that preserves `A`. -/
structure Auto where
  σ : Equiv.Perm V
  hT : ∀ x y, T (σ x) (σ y) ↔ T x y
  hA : ∀ x, InA (σ x) ↔ InA x

/-- The inverse automorphism. -/
def Auto.symm (a : Auto) : Auto where
  σ := a.σ.symm
  hT x y := by
    have h := a.hT (a.σ.symm x) (a.σ.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  hA x := by
    have h := a.hA (a.σ.symm x)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

/-- The multiplier by a nonzero square, as an automorphism of `T` preserving `A`. -/
def mulAuto (s : ZMod 67) (hs : s ≠ 0) (hsq : IsSquare s) : Auto where
  σ := mulPerm s hs
  hT x y := by
    rw [T_iff_paley, T_iff_paley]
    show paley (emb (mulV s hs x)) (emb (mulV s hs y)) ↔ _
    rw [emb_mulV, emb_mulV, paley_mulMap hs hsq]
  hA x := by
    rw [InA_iff, InA_iff]
    show paley 66 (emb (mulV s hs x)) ↔ _
    rw [emb_mulV]
    conv_lhs => rw [← mulMap_66 s]
    exact paley_mulMap hs hsq _ _

/-! ## Transitivity on `A` and on `B` -/

/-- The representative of the orbit of `w`: `0 ∈ A` if `w ∈ A`, and `1 ∈ B` otherwise. -/
def base (w : V) : V := if InA w then 0 else 1

theorem base_InA_iff (w : V) : InA (base w) ↔ InA w := by
  have h0 : InA 0 := by decide
  have h1 : ¬ InA 1 := by decide
  unfold base
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => h0⟩
  · exact ⟨fun h' => absurd h' h1, fun h' => absurd h' h⟩

/-- A nonzero nonsquare times `2⁻¹ = 34` is a square. -/
theorem nonsq_mul_34 : ∀ n < 67, n ≠ 0 → sqMask.testBit n = false →
    sqMask.testBit (n * 34 % 67) = true := by
  decide +kernel

theorem emb_add_one_ne_zero (w : V) : emb w + 1 ≠ 0 := by
  intro h
  apply emb_ne_66 w
  rw [← neg_one_eq_66]
  exact eq_neg_of_add_eq_zero_left h

theorem emb_sub_66 (w : V) : emb w - 66 = emb w + 1 := by
  rw [← neg_one_eq_66, sub_neg_eq_add]

theorem exists_auto (w : V) : ∃ a : Auto, a.σ (base w) = w := by
  have hemb0 : emb 0 = 0 := by simp [emb]
  have hemb1 : emb 1 = 1 := by simp [emb]
  by_cases hw : InA w
  · have hpal := (InA_iff w).1 hw
    have hsq : IsSquare (emb w + 1) := emb_sub_66 w ▸ hpal.2
    refine ⟨mulAuto _ (emb_add_one_ne_zero w) hsq, ?_⟩
    apply emb_injective
    show emb (mulV (emb w + 1) (emb_add_one_ne_zero w) (base w)) = emb w
    simp only [base, hw, ite_true]
    rw [emb_mulV, hemb0]
    unfold mulMap
    ring
  · have hnsq : ¬ IsSquare (emb w + 1) := by
      intro h
      exact hw ((InA_iff w).2 ⟨(emb_ne_66 w).symm, emb_sub_66 w ▸ h⟩)
    have hs : (emb w + 1) * 34 ≠ 0 :=
      mul_ne_zero (emb_add_one_ne_zero w) (by decide)
    have hsq : IsSquare ((emb w + 1) * 34) := by
      rw [isSquare_iff_sqMask, ZMod.val_mul]
      have hv : (34 : ZMod 67).val = 34 := rfl
      rw [hv]
      rw [isSquare_iff_sqMask, Bool.not_eq_true] at hnsq
      refine nonsq_mul_34 _ (ZMod.val_lt _) ?_ hnsq
      intro h0
      exact emb_add_one_ne_zero w ((ZMod.val_eq_zero _).1 h0)
    refine ⟨mulAuto _ hs hsq, ?_⟩
    apply emb_injective
    show emb (mulV ((emb w + 1) * 34) hs (base w)) = emb w
    simp only [base, hw, ite_false]
    rw [emb_mulV, hemb1]
    unfold mulMap
    have h68 : (34 : ZMod 67) * (1 + 1) = 1 := by decide
    rw [mul_assoc, h68, mul_one, add_sub_cancel_right]

end PaleyRepair
