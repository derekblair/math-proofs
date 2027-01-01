import MathProofs.HasseJump.AnnotationScript
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-! # Counting the verifier's truth tables

These cardinalities include records that no expression reaches. In a
marked layer the predicate on the inner records is unconstrained, so
the power of two counts every subset, including the empty one.
-/

namespace HasseJump.Clique.Verifier

def baseSize (m : ℕ) := 2 ^ (2 * 2 ^ m + 2 * 4 ^ m)

def tableSize : ℕ → ℕ → ℕ
  | 0, m => baseSize m
  | d+1, m => baseSize m * 2 ^ tableSize d (2 * m)

private def Sized (X : Type) (n : ℕ) : Prop := Finite X ∧ Nat.card X = n

private theorem ground (X : Type) [Finite X] : Sized X (Nat.card X) := ⟨inferInstance,rfl⟩

variable {X Y : Type} {m n : ℕ}

private theorem Sized.prod (x : Sized X m) (y : Sized Y n) : Sized (X × Y) (m * n) := by
  letI : Finite X := x.1
  letI : Finite Y := y.1
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  refine ⟨inferInstance,?_⟩
  rw [← x.2,← y.2]
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod]

private theorem Sized.arrow (x : Sized X m) (y : Sized Y n) : Sized (X → Y) (n ^ m) := by
  classical
  letI : Finite X := x.1
  letI : Finite Y := y.1
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  refine ⟨inferInstance,?_⟩
  rw [← x.2,← y.2]
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun]

private theorem size_bool : Sized Bool 2 :=
  ⟨inferInstance,by rw [Nat.card_eq_fintype_card,Fintype.card_bool]⟩

private theorem size_prop : Sized Prop 2 := by
  classical
  let e : Prop ≃ Bool :=
    { toFun := fun p => decide p
      invFun := fun b => b = true
      left_inv := fun _ => propext decide_eq_true_iff
      right_inv := fun _ => by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq] }
  exact ⟨finite_prop,(Nat.card_congr e).trans size_bool.2⟩

private def SizedFamily (d : ℕ) (F : Type → Type) : Prop :=
  ∀ {K : Type} {k : ℕ}, Sized K k → Sized (F K) (tableSize d k)

private theorem size_base : SizedFamily 0 Base := by
  intro K k hk
  have pred := hk.arrow size_prop
  have occ := pred.arrow size_prop
  have rel := size_bool.arrow (pred.arrow occ)
  have raw := occ.prod (occ.prod rel)
  have pairs : (2 ^ 2 ^ k) ^ 2 ^ k = 2 ^ 4 ^ k := by
    rw [← pow_mul,← mul_pow,show (2 : ℕ) * 2 = 4 by decide]
  have e : 2 ^ k + (2 ^ k + 4 ^ k * 2) = 2 * 2 ^ k + 2 * 4 ^ k := by ring
  rw [pairs,← pow_mul,← pow_add,← pow_add,e] at raw
  exact raw

private theorem size_layer {d : ℕ} {F : Type → Type} (h : SizedFamily d F) :
    SizedFamily (d+1) (Layer F) := by
  intro K k hk
  have marked : Sized (K × Prop) (2 * k) := by
    rw [Nat.mul_comm]
    exact hk.prod size_prop
  exact (size_base hk).prod ((h marked).arrow size_prop)

private theorem size_state : SizedFamily 4 State :=
  size_layer (size_layer (size_layer (size_layer size_base)))

private theorem size_ports (K : Type) [Finite K] : Sized (Ports K) (4 * Nat.card K) := by
  rw [Nat.mul_comm]
  exact (ground K).prod (size_bool.prod size_bool)

theorem card_base (K : Type) [Finite K] :
    Nat.card (Base K) = baseSize (Nat.card K) :=
  (size_base (ground K)).2

theorem card_layer (F : Type → Type) (K : Type) [Finite K] [Finite (F (K × Prop))] :
    Nat.card (Layer F K) = baseSize (Nat.card K) * 2 ^ Nat.card (F (K × Prop)) :=
  ((size_base (ground K)).prod ((ground (F (K × Prop))).arrow size_prop)).2

theorem card_state (K : Type) [Finite K] :
    Nat.card (State K) = tableSize 4 (Nat.card K) :=
  (size_state (ground K)).2

theorem Script.card_report (K : Type) [Finite K] :
    Nat.card (Script.Report K) = 2 * tableSize 4 (4 * Nat.card K) := by
  rw [Nat.mul_comm 2]
  exact ((size_state (size_ports K)).prod size_prop).2

/-- The temporary union state still distinguishes the children. -/
theorem card_tagged (K : Type) [Finite K] :
    Nat.card (State (Bool × Ports K)) = tableSize 4 (8 * Nat.card K) := by
  rw [show 8 * Nat.card K = 2 * (4 * Nat.card K) by ring]
  exact (size_state (size_bool.prod (size_ports K))).2

end HasseJump.Clique.Verifier
