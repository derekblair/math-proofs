import MathProofs.FranklHeightSixRestrictions.StarMoment
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective-Plane Sharpness of the Cubic Star-Moment Envelope

Complete Lean formalization of the sharp construction from
`research/reports/2026-11-29-frankl-height-six/frankl-rank-star-moment.md`
(PR #147 HEAD commit `86d09bd54`), proving that the three-term upper envelope
`α/4 + (3/2) α^2 - 4 α^3` from `StarMoment.lean` is exact along prime-order
projective planes `PG(2, q)`.

## Main results

* `Proj2 q`: canonical normalized projective coordinates for `PG(2, q)` over `ZMod q`
  (`|Proj2 q| = q^2 + q + 1`).
* `join_unique`: any two distinct points (or lines) of `PG(2, q)` determine a unique
  common incident line (or point), proved via the 3D cross-product identity over `ZMod q`.
* `card_bundle`: every point bundle in `PG(2, q)` has exact size `q + 1`.
* `projPlaneFamily q` / `projPlaneBases q`: the literal intersection-closed family of
  size `M = 2(q^2 + q + 1) + 1` consisting of `∅`, all `q^2 + q + 1` line singletons,
  and all `q^2 + q + 1` point bundles.
* `projPlane_second_order_quotient` & `projPlane_third_order_quotient`: exact rational
  formulas matching `frankl-rank-star-moment.md`:
  `(P_q - α_q/4)/α_q^2 = (12q^3 + 20q^2 + 20q + 7)/(8q^3 + 24q^2 + 28q + 24)` and
  `(P_q - α_q/4 - (3/2)α_q^2)/α_q^3 = -(16q^2 + 22q + 29)/(4(q + 2)^2)`.
* `cubic_star_moment_third_order_sharp`: along infinitely many prime orders `q`,
  `α_q → 0` while `(P_q - α_q/4 - (3/2)α_q^2)/α_q^3` approaches `-4` (strictly above `-4`
  and within `ε` of `-4`).
-/

namespace FranklHeightSixRestrictions

namespace ProjectivePlaneSharpness

open Finset StarMoment

/-! ## Canonical normalized coordinates for `PG(2, q)` -/

/-- Canonical normalized representatives for points and lines of `PG(2, q)`:
`affine a b` represents `(1, a, b)`, `lineInf a` represents `(0, 1, a)`, and
`pointInf` represents `(0, 0, 1)`. -/
inductive Proj2 (q : ℕ) : Type
  | affine (a b : ZMod q) : Proj2 q
  | lineInf (a : ZMod q) : Proj2 q
  | pointInf : Proj2 q
  deriving DecidableEq

/-- Equivalence `Proj2 q ≃ (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit)`. -/
def proj2Equiv (q : ℕ) : Proj2 q ≃ (ZMod q × ZMod q) ⊕ (ZMod q ⊕ Unit) where
  toFun
    | .affine a b => Sum.inl (a, b)
    | .lineInf a => Sum.inr (Sum.inl a)
    | .pointInf => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (a, b) => .affine a b
    | Sum.inr (Sum.inl a) => .lineInf a
    | Sum.inr (Sum.inr ()) => .pointInf
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩ | a | ⟨⟩ <;> rfl

instance instFintypeProj2 (q : ℕ) [NeZero q] : Fintype (Proj2 q) :=
  Fintype.ofEquiv _ (proj2Equiv q).symm

theorem card_proj2 (q : ℕ) [NeZero q] : Fintype.card (Proj2 q) = q ^ 2 + q + 1 := by
  rw [Fintype.card_congr (proj2Equiv q)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unique, ZMod.card]
  ring

/-- Canonical homogeneous triple `(x, y, z) ∈ (ZMod q)^3 \ {0}` of a projective point/line. -/
def coords {q : ℕ} : Proj2 q → ZMod q × ZMod q × ZMod q
  | .affine a b => (1, a, b)
  | .lineInf a => (0, 1, a)
  | .pointInf => (0, 0, 1)

/-- Self-dual projective incidence `p · l = 0` in `PG(2, q)`. -/
def incident {q : ℕ} (p l : Proj2 q) : Prop :=
  (coords p).1 * (coords l).1 + (coords p).2.1 * (coords l).2.1 + (coords p).2.2 * (coords l).2.2 = 0

instance instDecidableIncident {q : ℕ} (p l : Proj2 q) : Decidable (incident p l) :=
  inferInstanceAs (Decidable (_ = _))

theorem incident_comm {q : ℕ} (p l : Proj2 q) : incident p l ↔ incident l p := by
  unfold incident
  rw [mul_comm (coords p).1, mul_comm (coords p).2.1, mul_comm (coords p).2.2]

/-- Cross product in `(ZMod q)^3`. -/
def cross {q : ℕ} (p₁ p₂ : Proj2 q) : ZMod q × ZMod q × ZMod q :=
  ((coords p₁).2.1 * (coords p₂).2.2 - (coords p₁).2.2 * (coords p₂).2.1,
   (coords p₁).2.2 * (coords p₂).1 - (coords p₁).1 * (coords p₂).2.2,
   (coords p₁).1 * (coords p₂).2.1 - (coords p₁).2.1 * (coords p₂).1)

/-- Normalize a nonzero triple `(u, v, w) ∈ (ZMod q)^3` to its canonical `Proj2 q` representative. -/
def normalize {q : ℕ} [Fact q.Prime] (v : ZMod q × ZMod q × ZMod q) : Proj2 q :=
  if v.1 ≠ 0 then .affine (v.2.1 * v.1⁻¹) (v.2.2 * v.1⁻¹)
  else if v.2.1 ≠ 0 then .lineInf (v.2.2 * v.2.1⁻¹)
  else .pointInf

theorem normalize_coords_scale {q : ℕ} [Fact q.Prime] {v : ZMod q × ZMod q × ZMod q}
    (hv : v ≠ (0, 0, 0)) :
    ∃ c : ZMod q, c ≠ 0 ∧ coords (normalize v) = (c * v.1, c * v.2.1, c * v.2.2) := by
  unfold normalize
  by_cases h1 : v.1 ≠ 0
  · refine ⟨v.1⁻¹, inv_ne_zero h1, ?_⟩
    rw [ite_eq_left h1]
    simp only [coords, Prod.mk.injEq]
    exact ⟨(inv_mul_cancel₀ h1).symm, by ring, by ring⟩
  · push Not at h1
    by_cases h2 : v.2.1 ≠ 0
    · refine ⟨v.2.1⁻¹, inv_ne_zero h2, ?_⟩
      rw [ite_eq_right (not_not.2 h1), ite_eq_left h2]
      simp only [h1, coords, Prod.mk.injEq]
      exact ⟨by simp, (inv_mul_cancel₀ h2).symm, by ring⟩
    · push Not at h2
      have h3 : v.2.2 ≠ 0 := by
        intro h3
        exact hv (Prod.ext h1 (Prod.ext h2 h3))
      refine ⟨v.2.2⁻¹, inv_ne_zero h3, ?_⟩
      rw [ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 h2)]
      simp only [h1, h2, coords, Prod.mk.injEq]
      exact ⟨by simp, by simp, (inv_mul_cancel₀ h3).symm⟩

theorem cross_eq_zero_iff {q : ℕ} [Fact q.Prime] (p₁ p₂ : Proj2 q) :
    cross p₁ p₂ = (0, 0, 0) ↔ p₁ = p₂ := by
  constructor
  · intro h
    cases p₁ with
    | affine a₁ b₁ =>
      cases p₂ with
      | affine a₂ b₂ =>
        simp only [cross, coords, Prod.mk.injEq, one_mul, mul_one] at h
        have ha : a₁ = a₂ := (sub_eq_zero.1 h.2.2).symm
        have hb : b₁ = b₂ := sub_eq_zero.1 h.2.1
        rw [ha, hb]
      | lineInf a₂ =>
        simp only [cross, coords, Prod.mk.injEq, one_mul, mul_zero, sub_zero] at h
        exact absurd h.2.2 one_ne_zero
      | pointInf =>
        simp only [cross, coords, Prod.mk.injEq, one_mul, mul_zero, zero_sub, neg_eq_zero] at h
        exact absurd h.2.1 one_ne_zero
    | lineInf a₁ =>
      cases p₂ with
      | affine a₂ b₂ =>
        simp only [cross, coords, Prod.mk.injEq, zero_mul, one_mul, zero_sub, neg_eq_zero] at h
        exact absurd h.2.2 one_ne_zero
      | lineInf a₂ =>
        simp only [cross, coords, Prod.mk.injEq, one_mul, mul_one] at h
        have ha : a₁ = a₂ := (sub_eq_zero.1 h.1).symm
        rw [ha]
      | pointInf =>
        simp only [cross, coords, Prod.mk.injEq, one_mul, mul_zero, sub_zero] at h
        exact absurd h.1 one_ne_zero
    | pointInf =>
      cases p₂ with
      | affine a₂ b₂ =>
        simp only [cross, coords, Prod.mk.injEq, one_mul, zero_mul, sub_zero] at h
        exact absurd h.2.1 one_ne_zero
      | lineInf a₂ =>
        simp only [cross, coords, Prod.mk.injEq, zero_mul, one_mul, zero_sub, neg_eq_zero] at h
        exact absurd h.1 one_ne_zero
      | pointInf => rfl
  · rintro rfl
    simp only [cross, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

/-- Fundamental projective-plane axiom for `PG(2, q)`: any two distinct elements
determine a unique common incident element (both unique join of two points and unique
meet of two lines by `incident_comm`). -/
theorem join_unique {q : ℕ} [Fact q.Prime] {p₁ p₂ : Proj2 q} (hne : p₁ ≠ p₂) :
    ∃! l : Proj2 q, incident p₁ l ∧ incident p₂ l := by
  have hv : cross p₁ p₂ ≠ (0, 0, 0) := fun h => hne ((cross_eq_zero_iff p₁ p₂).1 h)
  obtain ⟨c, hc0, hcoords⟩ := normalize_coords_scale hv
  refine ⟨normalize (cross p₁ p₂), ⟨?_, ?_⟩, ?_⟩
  · unfold incident
    rw [hcoords]
    simp only [cross]
    ring
  · unfold incident
    rw [hcoords]
    simp only [cross]
    ring
  · intro l ⟨h1, h2⟩
    apply (cross_eq_zero_iff l (normalize (cross p₁ p₂))).1
    unfold incident at h1 h2
    rw [cross, hcoords]
    simp only [cross, Prod.mk.injEq]
    have hx : (coords l).2.1 * (c * ((coords p₁).1 * (coords p₂).2.1 - (coords p₁).2.1 * (coords p₂).1)) -
        (coords l).2.2 * (c * ((coords p₁).2.2 * (coords p₂).1 - (coords p₁).1 * (coords p₂).2.2)) =
        c * ((coords p₁).1 * ((coords p₂).1 * (coords l).1 + (coords p₂).2.1 * (coords l).2.1 + (coords p₂).2.2 * (coords l).2.2) -
          (coords p₂).1 * ((coords p₁).1 * (coords l).1 + (coords p₁).2.1 * (coords l).2.1 + (coords p₁).2.2 * (coords l).2.2)) := by
      ring
    have hy : (coords l).2.2 * (c * ((coords p₁).2.1 * (coords p₂).2.2 - (coords p₁).2.2 * (coords p₂).2.1)) -
        (coords l).1 * (c * ((coords p₁).1 * (coords p₂).2.1 - (coords p₁).2.1 * (coords p₂).1)) =
        c * ((coords p₁).2.1 * ((coords p₂).1 * (coords l).1 + (coords p₂).2.1 * (coords l).2.1 + (coords p₂).2.2 * (coords l).2.2) -
          (coords p₂).2.1 * ((coords p₁).1 * (coords l).1 + (coords p₁).2.1 * (coords l).2.1 + (coords p₁).2.2 * (coords l).2.2)) := by
      ring
    have hz : (coords l).1 * (c * ((coords p₁).2.2 * (coords p₂).1 - (coords p₁).1 * (coords p₂).2.2)) -
        (coords l).2.1 * (c * ((coords p₁).2.1 * (coords p₂).2.2 - (coords p₁).2.2 * (coords p₂).2.1)) =
        c * ((coords p₁).2.2 * ((coords p₂).1 * (coords l).1 + (coords p₂).2.1 * (coords l).2.1 + (coords p₂).2.2 * (coords l).2.2) -
          (coords p₂).2.2 * ((coords p₁).1 * (coords l).1 + (coords p₁).2.1 * (coords l).2.1 + (coords p₁).2.2 * (coords l).2.2)) := by
      ring
    rw [hx, hy, hz, h1, h2]
    exact ⟨by ring, by ring, by ring⟩

/-! ## Point bundles and exact bundle cardinality `q + 1` -/

/-- The bundle of all lines in `PG(2, q)` incident to a point `p`. -/
def bundle (q : ℕ) [Fact q.Prime] (p : Proj2 q) : Finset (Proj2 q) :=
  univ.filter (fun l => incident p l)

theorem mem_bundle {q : ℕ} [Fact q.Prime] {p l : Proj2 q} :
    l ∈ bundle q p ↔ incident p l := by
  simp [bundle]

theorem card_bundle (q : ℕ) [Fact q.Prime] (p : Proj2 q) :
    (bundle q p).card = q + 1 := by
  cases p with
  | pointInf =>
    have heq : bundle q .pointInf = insert (.lineInf 0) (univ.image (fun a : ZMod q => .affine a 0)) := by
      ext l
      simp only [mem_bundle, incident, coords, mem_insert, mem_image, mem_univ, true_and]
      cases l with
      | affine a b =>
        simp only [zero_mul, add_zero, zero_add, one_mul, reduceCtorEq, false_or, Proj2.affine.injEq]
        exact ⟨fun hb => ⟨a, rfl, hb.symm⟩, fun ⟨_, _, hb⟩ => hb.symm⟩
      | lineInf a =>
        simp only [zero_mul, add_zero, zero_add, one_mul, Proj2.lineInf.injEq,
          reduceCtorEq, exists_false, or_false]
      | pointInf =>
        simp only [zero_mul, add_zero, zero_add, one_mul, one_ne_zero, reduceCtorEq,
          exists_false, or_self]
    have hnot : Proj2.lineInf (0 : ZMod q) ∉ univ.image (fun a : ZMod q => Proj2.affine a 0) := by
      simp
    have hinj : Function.Injective (fun a : ZMod q => Proj2.affine a 0) := fun _ _ h => by
      injection h
    rw [heq, card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ, ZMod.card]
  | lineInf c =>
    by_cases hc : c = 0
    · subst hc
      have heq : bundle q (.lineInf 0) = insert .pointInf (univ.image (fun b : ZMod q => .affine 0 b)) := by
        ext l
        simp only [mem_bundle, incident, coords, mem_insert, mem_image, mem_univ, true_and]
        cases l with
        | affine a b =>
          simp only [zero_mul, zero_add, one_mul, add_zero, reduceCtorEq, false_or, Proj2.affine.injEq]
          exact ⟨fun ha => ⟨b, ha.symm, rfl⟩, fun ⟨_, ha, _⟩ => ha.symm⟩
        | lineInf a =>
          simp only [zero_mul, zero_add, one_mul, add_zero, one_ne_zero, reduceCtorEq,
            exists_false, or_self]
        | pointInf =>
          simp only [zero_mul, one_mul, add_zero, reduceCtorEq, exists_false, or_false]
      have hnot : Proj2.pointInf ∉ univ.image (fun b : ZMod q => Proj2.affine 0 b) := by simp
      have hinj : Function.Injective (fun b : ZMod q => Proj2.affine 0 b) := fun _ _ h => by
        injection h
      rw [heq, card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ, ZMod.card]
    · have heq : bundle q (.lineInf c) =
          insert (.lineInf (-c⁻¹)) (univ.image (fun b : ZMod q => .affine (-(c * b)) b)) := by
        ext l
        simp only [mem_bundle, incident, coords, mem_insert, mem_image, mem_univ, true_and]
        cases l with
        | affine a b =>
          simp only [zero_mul, zero_add, one_mul, reduceCtorEq, false_or, Proj2.affine.injEq]
          constructor
          · intro h; refine ⟨b, ?_, rfl⟩; exact (eq_neg_of_add_eq_zero_left h).symm
          · rintro ⟨b', ha, rfl⟩; rw [← ha]; ring
        | lineInf a =>
          simp only [zero_mul, zero_add, one_mul, Proj2.lineInf.injEq, reduceCtorEq,
            exists_false, or_false]
          constructor
          · intro h
            have hca : c * a = -1 := eq_neg_of_add_eq_zero_right h
            have := congrArg (c⁻¹ * ·) hca
            simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul, mul_neg, mul_one] at this
            exact this
          · rintro rfl
            rw [mul_neg, mul_inv_cancel₀ hc, add_neg_cancel]
        | pointInf =>
          simp only [mul_zero, zero_add, mul_one, hc, reduceCtorEq, exists_false, or_self]
      have hnot : Proj2.lineInf (-c⁻¹) ∉ univ.image (fun b : ZMod q => Proj2.affine (-(c * b)) b) := by
        simp
      have hinj : Function.Injective (fun b : ZMod q => Proj2.affine (-(c * b)) b) := fun _ _ h => by
        injection h
      rw [heq, card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ, ZMod.card]
  | affine c d =>
    by_cases hc : c = 0
    · subst hc
      by_cases hd : d = 0
      · subst hd
        have heq : bundle q (.affine 0 0) = insert .pointInf (univ.image (fun a : ZMod q => .lineInf a)) := by
          ext l
          simp only [mem_bundle, incident, coords, mem_insert, mem_image, mem_univ, true_and]
          cases l with
          | affine a b =>
            simp only [one_mul, zero_mul, add_zero, one_ne_zero, reduceCtorEq, exists_false, or_self]
          | lineInf a =>
            simp only [one_mul, zero_mul, add_zero, reduceCtorEq, false_or,
              Proj2.lineInf.injEq, exists_eq]
          | pointInf =>
            simp only [one_mul, zero_mul, add_zero, reduceCtorEq, exists_false, or_false]
        have hnot : Proj2.pointInf ∉ univ.image (fun a : ZMod q => Proj2.lineInf a) := by simp
        have hinj : Function.Injective (fun a : ZMod q => Proj2.lineInf a) := fun _ _ h => by
          injection h
        rw [heq, card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ, ZMod.card]
      · have heq : bundle q (.affine 0 d) =
            insert (.lineInf 0) (univ.image (fun a : ZMod q => .affine a (-d⁻¹))) := by
          ext l
          simp only [mem_bundle, incident, coords, mem_insert, mem_image, mem_univ, true_and]
          cases l with
          | affine a b =>
            simp only [one_mul, zero_mul, add_zero, reduceCtorEq, false_or, Proj2.affine.injEq]
            constructor
            · intro h
              have hdb : d * b = -1 := eq_neg_of_add_eq_zero_right h
              have := congrArg (d⁻¹ * ·) hdb
              simp only [← mul_assoc, inv_mul_cancel₀ hd, one_mul, mul_neg, mul_one] at this
              exact ⟨a, rfl, this.symm⟩
            · rintro ⟨a', rfl, rfl⟩
              rw [mul_neg, mul_inv_cancel₀ hd, add_neg_cancel]
          | lineInf a =>
            simp only [one_mul, zero_mul, zero_add, Proj2.lineInf.injEq, reduceCtorEq,
              exists_false, or_false]
            exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hd, fun ha => by rw [ha, mul_zero]⟩
          | pointInf =>
            simp only [one_mul, zero_mul, zero_add, mul_one, hd, reduceCtorEq, exists_false, or_self]
        have hnot : Proj2.lineInf (0 : ZMod q) ∉ univ.image (fun a : ZMod q => Proj2.affine a (-d⁻¹)) := by
          simp
        have hinj : Function.Injective (fun a : ZMod q => Proj2.affine a (-d⁻¹)) := fun _ _ h => by
          injection h
        rw [heq, card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ, ZMod.card]
    · by_cases hd : d = 0
      · subst hd
        have heq : bundle q (.affine c 0) =
            insert .pointInf (univ.image (fun b : ZMod q => .affine (-c⁻¹) b)) := by
          ext l
          simp only [mem_bundle, incident, coords, mem_insert, mem_image, mem_univ, true_and]
          cases l with
          | affine a b =>
            simp only [one_mul, zero_mul, add_zero, reduceCtorEq, false_or, Proj2.affine.injEq]
            constructor
            · intro h
              have hca : c * a = -1 := eq_neg_of_add_eq_zero_right h
              have := congrArg (c⁻¹ * ·) hca
              simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul, mul_neg, mul_one] at this
              exact ⟨b, this.symm, rfl⟩
            · rintro ⟨b', rfl, rfl⟩
              rw [mul_neg, mul_inv_cancel₀ hc, add_neg_cancel]
          | lineInf a =>
            simp only [mul_zero, zero_add, mul_one, zero_mul, add_zero, hc, reduceCtorEq,
              exists_false, or_self]
          | pointInf =>
            simp only [mul_zero, zero_mul, add_zero, reduceCtorEq, exists_false, or_false]
        have hnot : Proj2.pointInf ∉ univ.image (fun b : ZMod q => Proj2.affine (-c⁻¹) b) := by simp
        have hinj : Function.Injective (fun b : ZMod q => Proj2.affine (-c⁻¹) b) := fun _ _ h => by
          injection h
        rw [heq, card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ, ZMod.card]
      · have heq : bundle q (.affine c d) =
            insert (.lineInf (-(c * d⁻¹)))
              (univ.image (fun b : ZMod q => .affine (-(1 + d * b) * c⁻¹) b)) := by
          ext l
          simp only [mem_bundle, incident, coords, mem_insert, mem_image, mem_univ, true_and]
          cases l with
          | affine a b =>
            simp only [one_mul, reduceCtorEq, false_or, Proj2.affine.injEq]
            constructor
            · intro h
              have hca : c * a = -(1 + d * b) := by
                have h' : (1 + d * b) + c * a = 0 := by rw [← h]; ring
                exact eq_neg_of_add_eq_zero_right h'
              have := congrArg (· * c⁻¹) hca
              have h1 : c * a * c⁻¹ = a := by rw [mul_comm c a, mul_assoc, mul_inv_cancel₀ hc, mul_one]
              rw [h1] at this
              exact ⟨b, this.symm, rfl⟩
            · rintro ⟨b', rfl, rfl⟩
              have h1 : c * (-(1 + d * b') * c⁻¹) = -(1 + d * b') := by
                rw [mul_comm c, mul_assoc, inv_mul_cancel₀ hc, mul_one]
              rw [h1]; ring
          | lineInf a =>
            simp only [mul_zero, zero_add, mul_one, Proj2.lineInf.injEq, reduceCtorEq,
              exists_false, or_false]
            constructor
            · intro h
              have hda : d * a = -c := eq_neg_of_add_eq_zero_right h
              have := congrArg (· * d⁻¹) hda
              have h1 : d * a * d⁻¹ = a := by rw [mul_comm d a, mul_assoc, mul_inv_cancel₀ hd, mul_one]
              rw [h1] at this
              rw [this]; ring
            · rintro rfl
              have h1 : d * -(c * d⁻¹) = -c := by
                rw [mul_neg, mul_comm d, mul_assoc, inv_mul_cancel₀ hd, mul_one]
              rw [h1, add_neg_cancel]
          | pointInf =>
            simp only [mul_zero, zero_add, mul_one, hd, reduceCtorEq, exists_false, or_self]
        have hnot : Proj2.lineInf (-(c * d⁻¹)) ∉
            univ.image (fun b : ZMod q => Proj2.affine (-(1 + d * b) * c⁻¹) b) := by simp
        have hinj : Function.Injective (fun b : ZMod q => Proj2.affine (-(1 + d * b) * c⁻¹) b) :=
          fun _ _ h => by injection h
        rw [heq, card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ, ZMod.card]

theorem bundle_inter_eq_singleton {q : ℕ} [Fact q.Prime] {p₁ p₂ : Proj2 q} (hne : p₁ ≠ p₂) :
    ∃ l : Proj2 q, bundle q p₁ ∩ bundle q p₂ = {l} := by
  obtain ⟨l, hl, huniq⟩ := join_unique hne
  refine ⟨l, ?_⟩
  ext x
  simp only [mem_inter, mem_bundle, mem_singleton]
  exact ⟨fun hx => huniq x hx, fun h => h ▸ hl⟩

theorem bundle_injective (q : ℕ) [Fact q.Prime] : Function.Injective (bundle q) := by
  intro p₁ p₂ hEq
  by_contra hne
  obtain ⟨l, hl⟩ := bundle_inter_eq_singleton hne
  rw [hEq, inter_self] at hl
  have hcard : (bundle q p₂).card = 1 := by rw [hl, card_singleton]
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  rw [card_bundle] at hcard
  omega

/-! ## The literal intersection-closed projective-plane family -/

/-- The `m = q^2 + q + 1` rank-one line singletons in `PG(2, q)`. -/
def projPlaneBases (q : ℕ) [Fact q.Prime] : Finset (Finset (Proj2 q)) :=
  univ.image (fun l : Proj2 q => ({l} : Finset (Proj2 q)))

/-- The literal intersection-closed family of `M = 2(q^2 + q + 1) + 1` sets over the
lines of `PG(2, q)`: `∅`, all singletons `{l}`, and all point bundles `bundle q p`. -/
def projPlaneFamily (q : ℕ) [Fact q.Prime] : Finset (Finset (Proj2 q)) :=
  insert ∅ (projPlaneBases q ∪ univ.image (bundle q))

theorem mem_projPlaneFamily {q : ℕ} [Fact q.Prime] {A : Finset (Proj2 q)} :
    A ∈ projPlaneFamily q ↔ A = ∅ ∨ (∃ l : Proj2 q, A = {l}) ∨ (∃ p : Proj2 q, A = bundle q p) := by
  simp only [projPlaneFamily, projPlaneBases, mem_insert, mem_union, mem_image, mem_univ, true_and, eq_comm]

theorem projPlaneFamily_nonempty (q : ℕ) [Fact q.Prime] : (projPlaneFamily q).Nonempty :=
  ⟨∅, mem_projPlaneFamily.2 (Or.inl rfl)⟩

theorem projPlaneBases_subset (q : ℕ) [Fact q.Prime] : projPlaneBases q ⊆ projPlaneFamily q :=
  fun _ h => mem_insert_of_mem (mem_union_left _ h)

theorem projPlaneFamily_interClosed (q : ℕ) [Fact q.Prime] : InterClosed (projPlaneFamily q) := by
  intro A B hA hB
  rcases mem_projPlaneFamily.1 hA with rfl | ⟨l₁, rfl⟩ | ⟨p₁, rfl⟩
  · simp [projPlaneFamily]
  · by_cases hlB : l₁ ∈ B
    · have hEq : ({l₁} : Finset (Proj2 q)) ∩ B = {l₁} := by
        ext x; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hlB⟩⟩
      rw [hEq]; exact mem_projPlaneFamily.2 (Or.inr (Or.inl ⟨l₁, rfl⟩))
    · have hEq : ({l₁} : Finset (Proj2 q)) ∩ B = ∅ := by
        ext x; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl, hx⟩; exact hlB hx
      rw [hEq]; exact mem_projPlaneFamily.2 (Or.inl rfl)
  · rcases mem_projPlaneFamily.1 hB with rfl | ⟨l₂, rfl⟩ | ⟨p₂, rfl⟩
    · simp [projPlaneFamily]
    · by_cases hlA : l₂ ∈ bundle q p₁
      · have hEq : bundle q p₁ ∩ {l₂} = {l₂} := by
          ext x; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hlA, h⟩⟩
        rw [hEq]; exact mem_projPlaneFamily.2 (Or.inr (Or.inl ⟨l₂, rfl⟩))
      · have hEq : bundle q p₁ ∩ {l₂} = ∅ := by
          ext x; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
          rintro ⟨hx, rfl⟩; exact hlA hx
        rw [hEq]; exact mem_projPlaneFamily.2 (Or.inl rfl)
    · by_cases hp : p₁ = p₂
      · rw [hp, inter_self]; exact mem_projPlaneFamily.2 (Or.inr (Or.inr ⟨p₂, rfl⟩))
      · obtain ⟨l, hl⟩ := bundle_inter_eq_singleton hp
        rw [hl]; exact mem_projPlaneFamily.2 (Or.inr (Or.inl ⟨l, rfl⟩))

theorem projPlaneBases_incomp (q : ℕ) [Fact q.Prime] :
    ∀ X ∈ projPlaneBases q, ∀ Y ∈ projPlaneBases q, X ⊆ Y → X = Y := by
  intro X hX Y hY hXY
  rcases mem_image.1 hX with ⟨l₁, _, rfl⟩
  rcases mem_image.1 hY with ⟨l₂, _, rfl⟩
  have hmem : l₁ ∈ ({l₂} : Finset (Proj2 q)) := hXY (mem_singleton_self l₁)
  rw [mem_singleton.1 hmem]

theorem card_projPlaneBases (q : ℕ) [Fact q.Prime] :
    (projPlaneBases q).card = q ^ 2 + q + 1 := by
  unfold projPlaneBases
  have hinj : Function.Injective (fun l : Proj2 q => ({l} : Finset (Proj2 q))) :=
    fun _ _ h => singleton_injective h
  rw [card_image_of_injective _ hinj, card_univ, card_proj2]

theorem card_projPlaneFamily (q : ℕ) [Fact q.Prime] :
    (projPlaneFamily q).card = 2 * (q ^ 2 + q + 1) + 1 := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hdisj : Disjoint (projPlaneBases q) (univ.image (bundle q)) := by
    rw [disjoint_left]
    intro A hA1 hA2
    rcases mem_image.1 hA1 with ⟨l, _, rfl⟩
    rcases mem_image.1 hA2 with ⟨p, _, hEq⟩
    have hc := congrArg Finset.card hEq
    rw [card_bundle, card_singleton] at hc
    omega
  have hnot0 : (∅ : Finset (Proj2 q)) ∉ projPlaneBases q ∪ univ.image (bundle q) := by
    intro h0
    rcases mem_union.1 h0 with h1 | h2
    · rcases mem_image.1 h1 with ⟨l, _, hEq⟩
      exact singleton_ne_empty l hEq
    · rcases mem_image.1 h2 with ⟨p, _, hEq⟩
      have hc := congrArg Finset.card hEq
      rw [card_bundle, card_empty] at hc
      omega
  unfold projPlaneFamily
  rw [card_insert_of_notMem hnot0, card_union_of_disjoint hdisj, card_projPlaneBases,
    card_image_of_injective _ (bundle_injective q), card_univ, card_proj2]
  ring

/-- Every singleton base `{l}` has exact star size `q + 2` in `projPlaneFamily q`. -/
theorem occurs_projPlaneBases (q : ℕ) [Fact q.Prime] (l : Proj2 q) :
    occurs (projPlaneFamily q) {l} = q + 2 := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hfilt : (projPlaneFamily q).filter (({l} : Finset (Proj2 q)) ⊆ ·) =
      insert ({l} : Finset (Proj2 q)) ((bundle q l).image (bundle q)) := by
    ext A
    simp only [mem_filter, mem_projPlaneFamily, singleton_subset_iff, mem_insert, mem_image, mem_bundle]
    constructor
    · rintro ⟨rfl | ⟨l', rfl⟩ | ⟨p, rfl⟩, hlA⟩
      · exact absurd hlA (notMem_empty l)
      · left; rw [mem_singleton.1 hlA]
      · right; exact ⟨p, (incident_comm p l).1 (mem_bundle.1 hlA), rfl⟩
    · rintro (rfl | ⟨p, hlp, rfl⟩)
      · exact ⟨Or.inr (Or.inl ⟨l, rfl⟩), mem_singleton_self l⟩
      · exact ⟨Or.inr (Or.inr ⟨p, rfl⟩), mem_bundle.2 ((incident_comm l p).1 hlp)⟩
  have hnot : ({l} : Finset (Proj2 q)) ∉ (bundle q l).image (bundle q) := by
    intro hm
    rcases mem_image.1 hm with ⟨p, _, hEq⟩
    have hc := congrArg Finset.card hEq
    rw [card_bundle, card_singleton] at hc
    omega
  unfold occurs
  rw [hfilt, card_insert_of_notMem hnot,
    card_image_of_injOn (fun _ _ _ _ h => bundle_injective q h), card_bundle]

/-- Distinct singleton stars in `projPlaneFamily q` meet in exactly one point bundle (size `≤ 1`). -/
theorem projPlaneBases_star_inter_le_one (q : ℕ) [Fact q.Prime] :
    ∀ X ∈ projPlaneBases q, ∀ Y ∈ projPlaneBases q, X ≠ Y →
      ((projPlaneFamily q).filter (X ⊆ ·) ∩ (projPlaneFamily q).filter (Y ⊆ ·)).card ≤ 1 := by
  intro X hX Y hY hne
  rcases mem_image.1 hX with ⟨l₁, _, rfl⟩
  rcases mem_image.1 hY with ⟨l₂, _, rfl⟩
  have hlne : l₁ ≠ l₂ := fun h => hne (by rw [h])
  obtain ⟨p₀, hp₀, huniq⟩ := join_unique hlne
  refine card_le_one.2 fun A hA B hB => ?_
  have hA_eq : A = bundle q p₀ := by
    have h1 := mem_filter.1 (mem_inter.1 hA).1
    have h2 := mem_filter.1 (mem_inter.1 hA).2
    have hl1 : l₁ ∈ A := singleton_subset_iff.1 h1.2
    have hl2 : l₂ ∈ A := singleton_subset_iff.1 h2.2
    rcases mem_projPlaneFamily.1 h1.1 with rfl | ⟨l, rfl⟩ | ⟨p, rfl⟩
    · exact absurd hl1 (notMem_empty l₁)
    · exact absurd ((mem_singleton.1 hl1).trans (mem_singleton.1 hl2).symm) hlne
    · have hp : p = p₀ := huniq p ⟨(incident_comm p l₁).1 (mem_bundle.1 hl1),
        (incident_comm p l₂).1 (mem_bundle.1 hl2)⟩
      rw [hp]
  have hB_eq : B = bundle q p₀ := by
    have h1 := mem_filter.1 (mem_inter.1 hB).1
    have h2 := mem_filter.1 (mem_inter.1 hB).2
    have hl1 : l₁ ∈ B := singleton_subset_iff.1 h1.2
    have hl2 : l₂ ∈ B := singleton_subset_iff.1 h2.2
    rcases mem_projPlaneFamily.1 h1.1 with rfl | ⟨l, rfl⟩ | ⟨p, rfl⟩
    · exact absurd hl1 (notMem_empty l₁)
    · exact absurd ((mem_singleton.1 hl1).trans (mem_singleton.1 hl2).symm) hlne
    · have hp : p = p₀ := huniq p ⟨(incident_comm p l₁).1 (mem_bundle.1 hl1),
        (incident_comm p l₂).1 (mem_bundle.1 hl2)⟩
      rw [hp]
  exact hA_eq.trans hB_eq.symm

/-! ## Exact cubic star-moment formulas and third-order sharpness (`-4`) -/

/-- Exact star-size ratio `α_q = (q + 2) / (2(q^2 + q + 1) + 1)` for `PG(2, q)`. -/
noncomputable def projAlpha (q : ℕ) : ℝ :=
  ((q : ℝ) + 2) / (2 * ((q : ℝ) ^ 2 + (q : ℝ) + 1) + 1)

theorem projPlane_star_cap (q : ℕ) [Fact q.Prime] :
    ∀ X ∈ projPlaneBases q,
      (occurs (projPlaneFamily q) X : ℝ) = projAlpha q * ((projPlaneFamily q).card : ℝ) := by
  intro X hX
  rcases mem_image.1 hX with ⟨l, _, rfl⟩
  rw [occurs_projPlaneBases, card_projPlaneFamily]
  unfold projAlpha
  have hden : (2 * ((q : ℝ) ^ 2 + (q : ℝ) + 1) + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem projPlane_moment_exact (q : ℕ) [Fact q.Prime] :
    starCubicMoment (projPlaneFamily q) (projPlaneBases q) =
      ((q : ℝ) ^ 2 + (q : ℝ) + 1) * (projAlpha q) ^ 3 := by
  unfold starCubicMoment
  have hterm : ∀ X ∈ projPlaneBases q,
      ((occurs (projPlaneFamily q) X : ℝ) / ((projPlaneFamily q).card : ℝ)) ^ 3 = (projAlpha q) ^ 3 := by
    intro X hX
    rw [projPlane_star_cap q X hX]
    have hM_ne : ((projPlaneFamily q).card : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast card_pos.2 (projPlaneFamily_nonempty q))
    rw [mul_div_cancel_right₀ _ hM_ne]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_projPlaneBases]
  push_cast; ring

/-- Exact second-order quotient formula from `frankl-rank-star-moment.md`:
`(P_q - α_q/4) / α_q^2 = (12q^3 + 20q^2 + 20q + 7) / (8q^3 + 24q^2 + 28q + 24)`. -/
theorem projPlane_second_order_quotient (q : ℕ) [Fact q.Prime] :
    (starCubicMoment (projPlaneFamily q) (projPlaneBases q) - projAlpha q / 4) / (projAlpha q) ^ 2 =
      (12 * (q : ℝ) ^ 3 + 20 * (q : ℝ) ^ 2 + 20 * (q : ℝ) + 7) /
        (8 * (q : ℝ) ^ 3 + 24 * (q : ℝ) ^ 2 + 28 * (q : ℝ) + 24) := by
  rw [projPlane_moment_exact]
  unfold projAlpha
  have h1 : (q : ℝ) + 2 ≠ 0 := by positivity
  have h2 : 2 * ((q : ℝ) ^ 2 + (q : ℝ) + 1) + 1 ≠ 0 := by positivity
  have h3 : 8 * (q : ℝ) ^ 3 + 24 * (q : ℝ) ^ 2 + 28 * (q : ℝ) + 24 ≠ 0 := by positivity
  field_simp
  ring

/-- Exact third-order quotient formula from `frankl-rank-star-moment.md`:
`(P_q - α_q/4 - (3/2)α_q^2) / α_q^3 = -(16q^2 + 22q + 29) / (4(q + 2)^2)`. -/
theorem projPlane_third_order_quotient (q : ℕ) [Fact q.Prime] :
    (starCubicMoment (projPlaneFamily q) (projPlaneBases q) -
        projAlpha q / 4 - (3 / 2 : ℝ) * (projAlpha q) ^ 2) / (projAlpha q) ^ 3 =
      -(16 * (q : ℝ) ^ 2 + 22 * (q : ℝ) + 29) / (4 * ((q : ℝ) + 2) ^ 2) := by
  rw [projPlane_moment_exact]
  unfold projAlpha
  have h1 : (q : ℝ) + 2 ≠ 0 := by positivity
  have h2 : 2 * ((q : ℝ) ^ 2 + (q : ℝ) + 1) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Sharpness of the third-order cubic star-moment envelope `-4` along prime-order
projective planes: for every `ε > 0` and `α₀ > 0`, there exists a prime `q` whose
literal intersection-closed family `projPlaneFamily q` and rank-one bases
`projPlaneBases q` satisfy `0 < α_q ≤ α₀`, exact star cap `α_q`, pairwise overlap `≤ 1`,
and `-4 < (P_q - α_q/4 - (3/2)α_q^2)/α_q^3 ≤ -4 + ε`. -/
theorem cubic_star_moment_third_order_sharp :
    ∀ ε α₀ : ℝ, 0 < ε → 0 < α₀ →
      ∃ (q : ℕ) (_ : Fact q.Prime),
        0 < projAlpha q ∧ projAlpha q ≤ α₀ ∧
        (projPlaneFamily q).Nonempty ∧
        InterClosed (projPlaneFamily q) ∧
        projPlaneBases q ⊆ projPlaneFamily q ∧
        (∀ X ∈ projPlaneBases q, ∀ Y ∈ projPlaneBases q, X ⊆ Y → X = Y) ∧
        (∀ X ∈ projPlaneBases q, ∀ Y ∈ projPlaneBases q, X ≠ Y →
          ((projPlaneFamily q).filter (X ⊆ ·) ∩ (projPlaneFamily q).filter (Y ⊆ ·)).card ≤ 1) ∧
        (∀ X ∈ projPlaneBases q,
          (occurs (projPlaneFamily q) X : ℝ) ≤ projAlpha q * ((projPlaneFamily q).card : ℝ)) ∧
        -4 < (starCubicMoment (projPlaneFamily q) (projPlaneBases q) -
          projAlpha q / 4 - (3 / 2 : ℝ) * (projAlpha q) ^ 2) / (projAlpha q) ^ 3 ∧
        (starCubicMoment (projPlaneFamily q) (projPlaneBases q) -
          projAlpha q / 4 - (3 / 2 : ℝ) * (projAlpha q) ^ 2) / (projAlpha q) ^ 3 ≤ -4 + ε := by
  intro ε α₀ hε hα₀
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / α₀)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (12 / ε)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max 6 (max N₁ N₂))
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq6 : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hq_ge
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by linarith
  have hqN1 : 1 / α₀ < (q : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge)
  have hqN2 : 12 / ε < (q : ℝ) :=
    lt_of_lt_of_le hN₂ (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq_ge)
  refine ⟨q, ⟨hq_prime⟩, ?_, ?_, projPlaneFamily_nonempty q, projPlaneFamily_interClosed q,
    projPlaneBases_subset q, projPlaneBases_incomp q, projPlaneBases_star_inter_le_one q,
    fun X hX => le_of_eq (projPlane_star_cap q X hX), ?_, ?_⟩
  · unfold projAlpha; positivity
  · unfold projAlpha
    rw [div_le_iff₀ (by positivity)]
    have hqα : 1 < α₀ * (q : ℝ) := by
      have := mul_lt_mul_of_pos_left hqN1 hα₀
      rwa [mul_one_div_cancel (ne_of_gt hα₀)] at this
    have hnum : (q : ℝ) + 2 ≤ 2 * (q : ℝ) := by linarith
    have hden : 2 * (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) ^ 2 + (q : ℝ) + 1) + 1 := by linarith
    have h1 : 2 * (q : ℝ) < α₀ * (2 * (q : ℝ) ^ 2) := by
      have : α₀ * (2 * (q : ℝ) ^ 2) = (α₀ * (q : ℝ)) * (2 * (q : ℝ)) := by ring
      rw [this]; nlinarith only [hqα, hq2]
    have h2 : α₀ * (2 * (q : ℝ) ^ 2) ≤ α₀ * (2 * ((q : ℝ) ^ 2 + (q : ℝ) + 1) + 1) :=
      mul_le_mul_of_nonneg_left hden (le_of_lt hα₀)
    linarith
  · rw [projPlane_third_order_quotient]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hq2]
  · rw [projPlane_third_order_quotient]
    rw [div_le_iff₀ (by positivity)]
    have hqε : 12 < ε * (q : ℝ) := by
      have := mul_lt_mul_of_pos_left hqN2 hε
      rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this
    have hdiff : (-4 + ε) * (4 * ((q : ℝ) + 2) ^ 2) - (-(16 * (q : ℝ) ^ 2 + 22 * (q : ℝ) + 29)) =
        4 * ε * ((q : ℝ) + 2) ^ 2 - (42 * (q : ℝ) + 35) := by ring
    have h1 : 4 * (ε * (q : ℝ)) * (q : ℝ) ≤ 4 * ε * ((q : ℝ) + 2) ^ 2 := by
      have hsq : (q : ℝ) ^ 2 ≤ ((q : ℝ) + 2) ^ 2 := by nlinarith only [hq2]
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * ε)
      linarith [show 4 * (ε * (q : ℝ)) * (q : ℝ) = 4 * ε * (q : ℝ) ^ 2 by ring]
    have h2 : 48 * (q : ℝ) ≤ 4 * (ε * (q : ℝ)) * (q : ℝ) := by
      nlinarith only [hqε, hq2]
    have h3 : 42 * (q : ℝ) + 35 ≤ 48 * (q : ℝ) := by linarith
    linarith

end ProjectivePlaneSharpness

end FranklHeightSixRestrictions
