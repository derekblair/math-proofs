import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod

/-! # Materialized multiplicities for separator tables

Store the natural number itself in the row so subsequent lookups never
rerun child counts.
-/

namespace HasseJump.Frontier.Detour.Select.Mass
open Finset

variable {I A B C : Type}

abbrev Table (A : Type) := Finset (A × ℕ)

def eval (s : Table A) (f : A → ℕ) := ∑ p ∈ s, p.2 * f p.1

def collect [DecidableEq A] (s : Finset I) (key : I → A) (w : I → ℕ) : Table A :=
  (s.image key).image fun a => (a, ∑ i ∈ s with key i = a, w i)

theorem eval_collect [DecidableEq A] (s : Finset I) (key : I → A) (w : I → ℕ)
    (f : A → ℕ) : eval (collect s key w) f = ∑ i ∈ s, w i * f (key i) := by
  have maps : ∀ i ∈ s, key i ∈ s.image key := fun _ hi => mem_image_of_mem key hi
  unfold eval collect
  rw [sum_image (fun _ _ _ _ e => (Prod.mk.inj e).1),← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun a _ => ?_
  dsimp only
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem collect_card [DecidableEq A] (s : Finset I) (key : I → A) (w : I → ℕ) :
    (collect s key w).card = (s.image key).card :=
  card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1)

def combine [DecidableEq C] (s : Table A) (t : Table B)
    (ok : A → B → Bool) (step : A → B → C) : Table C :=
  collect ((s ×ˢ t).filter fun p => ok p.1.1 p.2.1)
    (fun p => step p.1.1 p.2.1) (fun p => p.1.2 * p.2.2)

theorem eval_combine [DecidableEq C] (s : Table A) (t : Table B)
    (ok : A → B → Bool) (step : A → B → C) (f : C → ℕ) :
    eval (combine s t ok step) f =
      eval s (fun a => eval t (fun b => if ok a b then f (step a b) else 0)) := by
  rw [combine,eval_collect,sum_filter,sum_product]
  simp only [eval,mul_sum,mul_assoc,mul_ite,mul_zero]

theorem combine_card [DecidableEq C] (s : Table A) (t : Table B)
    (ok : A → B → Bool) (step : A → B → C) :
    (combine s t ok step).card ≤ s.card * t.card := by
  rw [combine,collect_card,← card_product]
  exact card_image_le.trans (card_filter_le _ _)

end HasseJump.Frontier.Detour.Select.Mass
