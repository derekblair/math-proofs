import Mathlib

/-!
# Equality kernel, candidate Lean formalization

Uncompiled against the pinned toolchain. This file expresses the scalar
swap/correction identities and the subset expansion, not the full algorithm
or its complexity. Mathematical source: Ameli, Mohrin, Nederlof,
arXiv:2611.24750v1, §2.
-/

open scoped BigOperators

namespace SwapKernelCandidate

variable {A : Type*}

def flipPair (p : A × A) : A × A := (p.2, p.1)

@[simp] theorem flipPair_flipPair (p : A × A) : flipPair (flipPair p) = p := by
  cases p
  rfl

def indicator [DecidableEq A] (p q : A × A) : ℤ :=
  if p = q then 1 else 0

def orient [DecidableEq A] (p q : A × A) : ℤ :=
  indicator p q - indicator (flipPair p) q

theorem moveFlip [DecidableEq A] (p q : A × A) :
    indicator p (flipPair q) = indicator (flipPair p) q := by
  have h : p = flipPair q ↔ flipPair p = q := by
    constructor <;> intro h <;> simpa only [flipPair_flipPair] using congrArg flipPair h
  simp only [indicator, h]

theorem orient_flip_right [DecidableEq A] (p q : A × A) :
    orient p (flipPair q) = -orient p q := by
  simp only [orient, moveFlip, flipPair_flipPair]
  ring

theorem orient_flip_left [DecidableEq A] (p q : A × A) :
    orient (flipPair p) q = -orient p q := by
  simp only [orient, flipPair_flipPair]
  ring

def orderedTensor [Fintype A] [LinearOrder A] (x y : A × A) : ℤ :=
  ∑ p : A × A, if p.1 < p.2 then orient p x * orient p y else 0

theorem orderedTensor_of_lt [Fintype A] [LinearOrder A]
    (x y : A × A) (hx : x.1 < x.2) :
    orderedTensor x y = orient x y := by
  classical
  have hneq : flipPair x ≠ x := by
    intro he
    exact (ne_of_lt hx) (congrArg Prod.fst he).symm
  have hsingle :
      orderedTensor x y =
        (if x.1 < x.2 then orient x x * orient x y else 0) := by
    unfold orderedTensor
    apply Finset.sum_eq_single x
    · intro p _ hpx
      by_cases hp : p.1 < p.2
      · have hnflip : flipPair p ≠ x := by
          intro he
          have ht : p.2 < p.1 := by simpa [← he, flipPair] using hx
          exact (not_lt_of_ge (le_of_lt hp)) ht
        simp [hp, orient, indicator, hpx, hnflip]
      · simp [hp]
    · simp
  rw [hsingle]
  simp [hx, orient, indicator, hneq]

theorem orderedTensor_flip [Fintype A] [LinearOrder A] (x y : A × A) :
    orderedTensor (flipPair x) y = -orderedTensor x y := by
  unfold orderedTensor
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1 < p.2 <;> simp [h, orient_flip_right, neg_mul]

theorem orderedTensor_eq [Fintype A] [LinearOrder A] (x y : A × A) :
    orderedTensor x y = orient x y := by
  rcases lt_trichotomy x.1 x.2 with h | h | h
  · exact orderedTensor_of_lt x y h
  · have hf : flipPair x = x := by
      apply Prod.ext
      · exact h.symm
      · exact h
    have hz (p : A × A) : orient p x = 0 := by
      have ht := orient_flip_right p x
      rw [hf] at ht
      omega
    have hy : orient x y = 0 := by simp [orient, hf]
    simp [orderedTensor, hz, hy]
  · have ht := orderedTensor_of_lt (flipPair x) y (by simpa [flipPair] using h)
    rw [orderedTensor_flip, orient_flip_left] at ht
    omega

theorem digitExpansion {I : Type*} [DecidableEq I] [DecidableEq A]
    (D : Finset I) (x y : I → A × A) :
    (∏ i ∈ D, indicator (x i) (y i)) =
      ∑ S ∈ D.powerset,
        (∏ i ∈ S, indicator (flipPair (x i)) (y i)) *
          ∏ i ∈ D \ S, orient (x i) (y i) := by
  calc
    (∏ i ∈ D, indicator (x i) (y i)) =
        ∏ i ∈ D, (indicator (flipPair (x i)) (y i) + orient (x i) (y i)) := by
          apply Finset.prod_congr rfl
          intro i _
          simp [orient]
    _ = _ := Finset.prod_add
      (fun i => indicator (flipPair (x i)) (y i))
      (fun i => orient (x i) (y i)) D

#print axioms orderedTensor_eq
#print axioms digitExpansion

end SwapKernelCandidate
