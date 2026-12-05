import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

open scoped BigOperators

namespace AuditPassiveRouting

variable {G : Type*} [AddCommGroup G] {n : Nat}

/-- Encodings with additive shares whose sum is the underlying symbol. -/
def Sharing (n : Nat) (x : G) := { v : Fin (n+1) → G // ∑ i, v i = x }

theorem one_shift_sum (p : Fin (n+1)) (z : G) :
    (∑ i : Fin (n+1), if i = p then z else 0) = z := by
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ h
    simp [h]
  · intro h
    exact (h (Finset.mem_univ p)).elim

/-- Rebase additive sharings by changing only one unseen route. This gives
a bijection, so every observation excluding that route has exactly the same
multiplicity for every underlying symbol in a finite abelian group. -/
def rebase (p : Fin (n+1)) (x y : G) :
    Sharing n x ≃ Sharing n y where
  toFun a := ⟨fun i => a.1 i + (if i = p then y - x else 0), by
    rw [Finset.sum_add_distrib, a.2, one_shift_sum]
    abel⟩
  invFun a := ⟨fun i => a.1 i + (if i = p then x - y else 0), by
    rw [Finset.sum_add_distrib, a.2, one_shift_sum]
    abel⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    by_cases h : i = p
    · simp [h]
      abel
    · simp [h]
  right_inv a := by
    apply Subtype.ext
    funext i
    by_cases h : i = p
    · simp [h]
      abel
    · simp [h]

theorem rebase_preserves_seen
    (p i : Fin (n+1)) (h : i ≠ p) (x y : G) (a : Sharing n x) :
    ((rebase p x y) a).1 i = a.1 i := by
  simp [rebase, h]

#print axioms rebase
#print axioms rebase_preserves_seen
end AuditPassiveRouting
