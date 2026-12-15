import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# Exponents in the determinant expansion

Nonzero summands select distinct jet orders in each block. The smallest
sum is attained precisely at the initial segment in every block.
Reflecting all orders bounds the other end of the interval.
-/

namespace PooledExposure
open Finset

abbrev Row {J : Type} (e : J → ℕ) := Σ j, Fin (e j)
abbrev Pick {J : Type} (e k : J → ℕ) := ∀ i : Row e, Fin (k i.1)

def triangle (n : ℕ) := ∑ i ∈ range n, i

private lemma least {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) :
    triangle n ≤ ∑ i, f i ∧ (triangle n = ∑ i, f i ↔ ∀ i, f i < n) := by
  let s := univ.image f
  have hs : s.card = n := by simp [s, card_image_of_injective _ hf]
  let g := s.orderEmbOfFin hs
  have low (i : Fin n) : i.val ≤ g i := by
    obtain ⟨a,ha⟩ := i
    induction a with
    | zero => exact Nat.zero_le _
    | succ a ih =>
      have h : a < n := by omega
      exact Nat.succ_le_of_lt ((ih h).trans_lt
        (g.strictMono (show (⟨a,h⟩ : Fin n) < ⟨a+1,ha⟩ from Fin.mk_lt_mk.mpr (by omega))))
  have sumf : ∑ i, f i = ∑ i, g i := by
    calc
      _ = ∑ i ∈ s, i := (sum_image (f := id) hf.injOn).symm
      _ = _ := by
        rw [← image_orderEmbOfFin_univ s hs]
        exact sum_image g.injective.injOn
  have ht : triangle n = ∑ i : Fin n, i.val := (Fin.sum_univ_eq_sum_range id n).symm
  refine ⟨by rw [sumf, ht]; exact sum_le_sum fun i _ => low i, ?_⟩
  constructor
  · intro h i
    rw [sumf, ht] at h
    have hall := (sum_eq_sum_iff_of_le (s := univ) (f := fun i : Fin n => i.val)
      (g := fun i => g i) (fun i _ => low i)).mp h
    have hi : f i ∈ s := mem_image_of_mem f (mem_univ i)
    rw [← image_orderEmbOfFin_univ s hs] at hi
    obtain ⟨j,hj,hji⟩ := mem_image.mp hi
    rw [← hji, ← show j.val = s.orderEmbOfFin hs j from hall j hj]
    exact j.isLt
  · intro h
    have he : s = range n := eq_of_subset_of_card_le (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (h i)) (by rw [card_range, hs])
    unfold triangle
    rw [← he]
    exact sum_image hf.injOn

private lemma greatest {n k : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f)
    (hk : ∀ i, f i < k) (hn : n ≤ k) :
    ∑ i, f i ≤ triangle n + n * (k - n) := by
  by_cases h : n = 0
  · subst n; simp [triangle]
  let g := fun i => k - 1 - f i
  have hg : Function.Injective g := by
    intro i j hij
    apply hf
    have := hk i
    have := hk j
    unfold g at hij
    omega
  have hs : (∑ i, f i) + ∑ i, g i = n * (k - 1) := by
    rw [← sum_add_distrib]
    have hi (i) : f i + g i = k - 1 := by unfold g; have := hk i; omega
    simp [hi]
  have ht : triangle n * 2 = n * (n - 1) := sum_range_id_mul_two n
  have hl := (least g hg).1
  rw [show k - 1 = (n - 1) + (k - n) by omega, Nat.mul_add, ← ht] at hs
  omega

variable {J : Type} {e k : J → ℕ}

def Distinct (f : Pick e k) := ∀ j, Function.Injective (fun i : Fin (e j) => (f ⟨j,i⟩).val)

def Initial (f : Pick e k) := ∀ i, (f i).val < e i.1

variable [Fintype J]

def weight (f : Pick e k) := ∑ i, (f i).val

def baseWeight (e : J → ℕ) := ∑ j, triangle (e j)

def width (e k : J → ℕ) := ∑ j, e j * (k j - e j)

theorem weight_range (h : ∀ j, e j ≤ k j) {f : Pick e k} (hd : Distinct f) :
    baseWeight e ≤ weight f ∧ weight f ≤ baseWeight e + width e k ∧
    (baseWeight e = weight f ↔ Initial f) := by
  have hl (j : J) := least _ (hd j)
  unfold weight baseWeight width
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  refine ⟨sum_le_sum fun j _ => (hl j).1,
    sum_le_sum fun j _ => greatest _ (hd j) (fun i => (f ⟨j,i⟩).isLt) (h j), ?_⟩
  rw [sum_eq_sum_iff_of_le (fun j _ => (hl j).1)]
  exact ⟨fun ht ⟨j,i⟩ => (hl j).2.mp (ht j (mem_univ _)) i,
    fun ht j _ => (hl j).2.mpr (fun i => ht ⟨j,i⟩)⟩

end PooledExposure
