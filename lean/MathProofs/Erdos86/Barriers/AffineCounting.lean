import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counting with affine maps over `F₂`

Two counting facts used by the proof of PROOF.md Theorem 1. Neither depends on the hypercube.

* `card_filter_affine_mul_le` (fibres): let `A` be a matrix over `F₂` with columns indexed by `ι`
  and `c` a vector. For every property `P` of output vectors,
  `#{v | P (c + A v)} · 2^{rank A} ≤ #{w | P w} · 2^{|ι|}`. Every fibre of `v ↦ c + A v` is empty
  or a translate of `ker A` (`card_fiber_le`), and `|ker A| · 2^{rank A} = 2^{|ι|}` by rank–nullity
  (`card_ker_mul_pow_rank`).
* `card_lowWeight_mul_le` (small weight): for `t > 0`, the vectors `w ∈ F₂^d` with `t·|w| ≤ d`
  number at most `(t + 1)^d · t^{⌊d/t⌋} / t^d`. This is the binomial expansion of `(t + 1)^d`,
  with the weight `t` on each zero coordinate.
-/

namespace MathProofs.Erdos86.Barriers

namespace AffineCounting

open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Rank–nullity, counted: `|ker A| · 2^{rank A} = 2^{|ι|}` over `F₂`. -/
theorem card_ker_mul_pow_rank (A : Matrix κ ι (ZMod 2)) :
    (univ.filter fun v : ι → ZMod 2 => A *ᵥ v = 0).card * 2 ^ A.rank = 2 ^ Fintype.card ι := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Nat.card (LinearMap.ker A.mulVecLin) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have h3 : Nat.card (LinearMap.ker A.mulVecLin) =
      (univ.filter fun v : ι → ZMod 2 => A *ᵥ v = 0).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply])
  rw [← h3, h2, Matrix.rank, ← pow_add, add_comm, h1]

omit [DecidableEq κ] in
/-- A fibre of the affine map `v ↦ c + A v` is no larger than `ker A`. -/
theorem card_fiber_le (A : Matrix κ ι (ZMod 2)) (c w : κ → ZMod 2) :
    (univ.filter fun v : ι → ZMod 2 => c + A *ᵥ v = w).card ≤
      (univ.filter fun v : ι → ZMod 2 => A *ᵥ v = 0).card := by
  by_cases h : ∃ v₀, c + A *ᵥ v₀ = w
  · obtain ⟨v₀, hv₀⟩ := h
    refine card_le_card_of_injOn (fun v => v - v₀) ?_ ?_
    · intro v hv
      rw [mem_coe, mem_filter] at hv ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [Matrix.mulVec_sub, add_left_cancel (hv.2.trans hv₀.symm), sub_self]
    · intro v _ v' _ hvv
      exact sub_left_injective hvv
  · have h0 : (univ.filter fun v : ι → ZMod 2 => c + A *ᵥ v = w) = ∅ :=
      filter_eq_empty_iff.2 fun v _ hv => h ⟨v, hv⟩
    rw [h0, card_empty]
    exact Nat.zero_le _

/-- **Fibre count.** For every property `P` of output vectors,
`#{v | P (c + A v)} · 2^{rank A} ≤ #{w | P w} · 2^{|ι|}`. -/
theorem card_filter_affine_mul_le (A : Matrix κ ι (ZMod 2)) (c : κ → ZMod 2)
    (P : (κ → ZMod 2) → Prop) [DecidablePred P] :
    (univ.filter fun v : ι → ZMod 2 => P (c + A *ᵥ v)).card * 2 ^ A.rank ≤
      (univ.filter P).card * 2 ^ Fintype.card ι := by
  rw [← card_ker_mul_pow_rank A, card_eq_sum_card_fiberwise (f := fun v => c + A *ᵥ v)
    (t := univ.filter P) (fun v hv => by simpa using hv), sum_mul]
  calc ∑ w ∈ univ.filter P,
        ((univ.filter fun v : ι → ZMod 2 => P (c + A *ᵥ v)).filter
          fun v => c + A *ᵥ v = w).card * 2 ^ A.rank
      ≤ ∑ _w ∈ univ.filter P,
          (univ.filter fun v : ι → ZMod 2 => A *ᵥ v = 0).card * 2 ^ A.rank := by
        refine sum_le_sum fun w _ => Nat.mul_le_mul_right _ ?_
        refine (card_le_card fun v hv => ?_).trans (card_fiber_le A c w)
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact hv.2
    _ = (univ.filter P).card *
          ((univ.filter fun v : ι → ZMod 2 => A *ᵥ v = 0).card * 2 ^ A.rank) := by
        rw [sum_const, smul_eq_mul]

/-- The weighted count `Σ_w t^{#zeros(w)} = (t + 1)^d` over `w ∈ F₂^d`. -/
theorem sum_pow_card_zeros (t : ℕ) :
    ∑ w : κ → ZMod 2, t ^ (univ.filter fun j => w j = 0).card = (t + 1) ^ Fintype.card κ := by
  have h1 : ∀ w : κ → ZMod 2, t ^ (univ.filter fun j => w j = 0).card =
      ∏ j, (if w j = 0 then t else 1) := by
    intro w
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  have h2 : ∑ v : ZMod 2, (if v = 0 then t else 1) = t + 1 := by
    rw [sum_ite, sum_const, sum_const, filter_eq', filter_ne']
    simp [ZMod.card]
  simp_rw [h1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => (univ : Finset (ZMod 2)))
    (fun _ v => if v = 0 then t else 1), h2, prod_const, card_univ]

/-- **Small weight.** For `t > 0`, the vectors `w ∈ F₂^d` with `t · |w| ≤ d` satisfy
`#{w | t · |w| ≤ d} · t^d ≤ (t + 1)^d · t^{⌊d/t⌋}`. -/
theorem card_lowWeight_mul_le {t : ℕ} (ht : 0 < t) :
    (univ.filter fun w : κ → ZMod 2 =>
        t * (univ.filter fun j => w j = 1).card ≤ Fintype.card κ).card * t ^ Fintype.card κ ≤
      (t + 1) ^ Fintype.card κ * t ^ (Fintype.card κ / t) := by
  set d := Fintype.card κ with hd
  have hle : ∀ w ∈ univ.filter (fun w : κ → ZMod 2 =>
      t * (univ.filter fun j => w j = 1).card ≤ d),
      t ^ d ≤ t ^ (univ.filter fun j => w j = 0).card * t ^ (d / t) := by
    intro w hw
    rw [mem_filter] at hw
    have hsplit : (univ.filter fun j => w j = 0).card + (univ.filter fun j => w j = 1).card =
        d := by
      rw [hd, ← card_univ, ← card_filter_add_card_filter_not (s := univ)
        (fun j => w j = 0)]
      congr 2
      ext j
      simp only [mem_filter, mem_univ, true_and]
      generalize w j = v
      revert v
      decide
    have hwt : (univ.filter fun j => w j = 1).card ≤ d / t :=
      (Nat.le_div_iff_mul_le ht).2 (by rw [mul_comm]; exact hw.2)
    calc t ^ d = t ^ (univ.filter fun j => w j = 0).card *
          t ^ (univ.filter fun j => w j = 1).card := by rw [← pow_add, hsplit]
      _ ≤ t ^ (univ.filter fun j => w j = 0).card * t ^ (d / t) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht hwt)
  calc (univ.filter fun w : κ → ZMod 2 =>
          t * (univ.filter fun j => w j = 1).card ≤ d).card * t ^ d
      = ∑ _w ∈ univ.filter (fun w : κ → ZMod 2 =>
          t * (univ.filter fun j => w j = 1).card ≤ d), t ^ d := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ univ.filter (fun w : κ → ZMod 2 =>
          t * (univ.filter fun j => w j = 1).card ≤ d),
          t ^ (univ.filter fun j => w j = 0).card * t ^ (d / t) := sum_le_sum hle
    _ ≤ ∑ w : κ → ZMod 2, t ^ (univ.filter fun j => w j = 0).card * t ^ (d / t) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = (t + 1) ^ d * t ^ (d / t) := by rw [← sum_mul, sum_pow_card_zeros]

end AffineCounting

end MathProofs.Erdos86.Barriers
