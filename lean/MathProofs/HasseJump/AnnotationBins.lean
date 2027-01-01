import MathProofs.HasseJump.AnnotationScript
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Multiplicities for finite annotation tables

Only counts at stored keys enter an evaluation. When a transition sends
several keys to the same report, add their counts before the next step.
-/

namespace HasseJump.Clique.Verifier
open Finset
open scoped Classical
noncomputable section

structure Bins (A : Type) where
  keys : Finset A
  count : A → ℕ

namespace Bins
variable {A B : Type}

def eval (s : Bins A) (f : A → ℕ) : ℕ :=
  ∑ a ∈ s.keys, s.count a * f a

def unit (s : Finset A) : Bins A := ⟨s,fun _ => 1⟩

def push (s : Bins A) (g : A → B) : Bins B where
  keys := s.keys.image g
  count b := ∑ a ∈ s.keys.filter (fun a => g a = b), s.count a

def times (s : Bins A) (t : Bins B) : Bins (A × B) where
  keys := s.keys ×ˢ t.keys
  count p := s.count p.1 * t.count p.2

theorem eval_unit (s : Finset A) (f : A → ℕ) :
    (unit s).eval f = ∑ a ∈ s, f a := by
  simp only [eval,unit,one_mul]

theorem eval_push (s : Bins A) (g : A → B) (f : B → ℕ) :
    (s.push g).eval f = s.eval (fun a => f (g a)) := by
  have maps : ∀ a ∈ s.keys, g a ∈ s.keys.image g :=
    fun _ ha => mem_image_of_mem g ha
  simp only [eval,push]
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro b _
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

theorem eval_times (s : Bins A) (t : Bins B) (f : A × B → ℕ) :
    (s.times t).eval f = s.eval (fun a => t.eval (fun b => f (a,b))) := by
  simp only [eval,times,sum_product,mul_sum,mul_assoc]

end Bins
end
end HasseJump.Clique.Verifier
