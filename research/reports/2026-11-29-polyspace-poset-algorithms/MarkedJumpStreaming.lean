import Mathlib

open Finset
namespace MarkedJumpStreaming

inductive Kind where
  | required | forbidden | tally
  deriving DecidableEq

section algebra

variable {R : Type*} [CommRing R]

def omitted (z w : R) : Kind → R
  | .required => -z
  | .forbidden => 1
  | .tally => 1-z*w

def forced (z w : R) (adj : Bool) : Kind → R
  | .required => if adj then 1 else z
  | .forbidden => -(if adj then 1 else z)
  | .tally => (if adj then 1 else z)*(w-1)

def value (w : R) (adj : Bool) : Kind → R
  | .required => if adj then 1 else 0
  | .forbidden => if adj then 0 else 1
  | .tally => if adj then w else 1

theorem per_edge_factor (z w : R) (adj : Bool) (k : Kind) :
    omitted z w k + forced z w adj k = (1-z)*value w adj k := by
  cases adj <;> cases k <;> simp [omitted,forced,value] <;> ring

theorem subset_factor {ι : Type*} [DecidableEq ι] (M : Finset ι)
    (mark : ι → Kind) (adj : ι → Bool) (z w : R) :
    (∑ T ∈ M.powerset,
      (∏ e ∈ T, forced z w (adj e) (mark e)) *
      (∏ e ∈ M \ T, omitted z w (mark e))) =
      (1-z)^M.card * ∏ e ∈ M, value w (adj e) (mark e) := by
  rw [← Finset.prod_add]
  simp_rw [add_comm (forced z w _ _) (omitted z w _), per_edge_factor]
  rw [Finset.prod_mul_distrib,Finset.prod_const]

end algebra

section relation

variable {α : Type*}

theorem index_increase_of_transGen (idx : α → ℕ) {P : α → α → Prop}
    (mono : ∀ ⦃a b⦄, P a b → idx a < idx b)
    {a b : α} (h : Relation.TransGen P a b) : idx a < idx b := by
  induction h using Relation.TransGen.trans_induction_on with
  | single he => exact mono he
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem consecutive_transGen_is_direct (idx : α → ℕ) {P : α → α → Prop}
    (mono : ∀ ⦃a b⦄, P a b → idx a < idx b)
    {a b : α} (h : Relation.TransGen P a b)
    (step : idx b = idx a + 1) : P a b := by
  induction h with
  | single he => exact he
  | tail h₁ h₂ _ =>
      have r₁ := index_increase_of_transGen idx mono h₁
      have r₂ := mono h₂
      omega

def forceAlong (idx : α → ℕ) (P marked : α → α → Prop) (a b : α) : Prop :=
  P a b ∨ (marked a b ∧ idx a < idx b)

theorem consecutive_forced_comparison (idx : α → ℕ) {P marked : α → α → Prop}
    (mono : ∀ ⦃a b⦄, P a b → idx a < idx b)
    {a b : α} (step : idx b = idx a + 1) :
    Relation.TransGen (forceAlong idx P marked) a b ↔ P a b ∨ marked a b := by
  have mono' : ∀ ⦃x y⦄, forceAlong idx P marked x y → idx x < idx y := by
    intro x y h
    rcases h with h | h
    · exact mono h
    · exact h.2
  constructor
  · intro h
    rcases consecutive_transGen_is_direct idx mono' h step with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  · intro h
    apply Relation.TransGen.single
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h,by omega⟩

theorem forced_acyclic (idx : α → ℕ) {P marked : α → α → Prop}
    (mono : ∀ ⦃a b⦄, P a b → idx a < idx b) (a : α) :
    ¬ Relation.TransGen (forceAlong idx P marked) a a := by
  intro h
  exact (Nat.lt_irrefl _) (index_increase_of_transGen idx (by
    intro x y hh
    rcases hh with h₁ | h₂
    · exact mono h₁
    · exact h₂.2) h)

end relation

#print axioms subset_factor
#print axioms consecutive_transGen_is_direct
#print axioms consecutive_forced_comparison
#print axioms forced_acyclic

end MarkedJumpStreaming
