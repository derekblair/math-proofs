import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace SheehanRectangleSwitch
open scoped BigOperators

/-- Encode reference sign by 0 for parallel and 1 for crossed. A switch
is Hamiltonian exactly when the two orientation bits xor to this sign. -/
def SignedSingle (left right σ : Bool) : Bool := (left ^^ right) == σ

theorem signedSingle_covariance (l r σ flipL flipR : Bool) :
    SignedSingle (l ^^ flipL) (r ^^ flipR) (σ ^^ flipL ^^ flipR) =
      SignedSingle l r σ := by
  cases l <;> cases r <;> cases σ <;> cases flipL <;> cases flipR <;> decide

theorem opposite_parallel_choices (l r σ : Bool) :
    SignedSingle l r σ || SignedSingle l r (!σ) = true := by
  cases l <;> cases r <;> cases σ <;> decide

/-- Additive sign form of the obstruction to orienting red intervals so
every rectangle is separating. Along any permutation cycle of constraints
the product of target relative signs must be positive. -/
theorem sign_telescope {ι : Type} [Fintype ι]
    (next : ι ≃ ι) (eps target : ι → ZMod 2)
    (h : ∀ i, eps i + eps (next i) = target i) :
    (∑ i, target i) = 0 := by
  classical
  have hnext : (∑ i, eps (next i)) = ∑ i, eps i := Equiv.sum_comp next eps
  calc
    (∑ i, target i) = ∑ i, (eps i + eps (next i)) := by simp only [h]
    _ = (∑ i, eps i) + ∑ i, eps i := by rw [Finset.sum_add_distrib, hnext]
    _ = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [← two_mul, h2, zero_mul]

/-- Abstract directed reconnection: original red cut successors (Fin 4)
are cyclic. A separating rectangle swaps the two red successor assignments.
The next cut index is the swapped index's cyclic successor. -/
def turn (p : Fin 4 → Fin 4) (i : Fin 4) : Fin 4 :=
  ⟨((p i).val + 1) % 4, Nat.mod_lt _ (by decide)⟩

def trans (i j : Fin 4) (x : Fin 4) : Fin 4 :=
  if x == i then j else if x == j then i else x

def reachesAll (f : Fin 4 → Fin 4) : Bool :=
  let x := f 0
  let y := f x
  let z := f y
  (x != 0) && (y != 0) && (z != 0) &&
    (x != y) && (x != z) && (y != z) && (f z == 0)

theorem interlaced_two_switch : reachesAll (turn (trans 0 2 ∘ trans 1 3)) = true := by
  decide

theorem noninterlaced_two_switch :
    reachesAll (turn (trans 0 1 ∘ trans 2 3)) = false ∧
    reachesAll (turn (trans 0 3 ∘ trans 1 2)) = false := by
  decide

theorem each_single_interlaced_switch_separates :
    reachesAll (turn (trans 0 2)) = false ∧
    reachesAll (turn (trans 1 3)) = false := by
  decide

#print axioms signedSingle_covariance
#print axioms opposite_parallel_choices
#print axioms sign_telescope
#print axioms interlaced_two_switch
#print axioms noninterlaced_two_switch
#print axioms each_single_interlaced_switch_separates
end SheehanRectangleSwitch
