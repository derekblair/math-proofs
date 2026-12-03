import Mathlib

/-! A same-length lift of a simple circuit with zero additive return gain. -/
namespace Mathproofs.AdditiveCircuitLift

open scoped BigOperators

variable {V F : Type*} [AddCommGroup F]

def next (n : Nat) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

def weight {n : Nat} (hn : 0 < n) (p : Fin n → V) (v : V → V → F) (j : Nat) : F :=
  if h : j < n then v (p ⟨j,h⟩) (p (next n hn ⟨j,h⟩)) else 0

def phase (v : Nat → F) (i : Nat) : F :=
  ∑ j ∈ Finset.range i, v j

def lift {n : Nat} (hn : 0 < n) (p : Fin n → V) (v : V → V → F)
    (s : F) (i : Fin n) : V × F :=
  (p i, s + phase (weight hn p v) i.val)

theorem phase_next {n : Nat} (hn : 0 < n) (v : Nat → F)
    (hret : phase v n = 0) (i : Fin n) :
    phase v (next n hn i).val = phase v i.val + v i.val := by
  change phase v ((i.val + 1) % n) = phase v i.val + v i.val
  by_cases h : i.val + 1 < n
  · simp only [Nat.mod_eq_of_lt h]
    exact Finset.sum_range_succ v i.val
  · have hh : i.val + 1 = n := by
      have := i.isLt
      omega
    rw [hh, Nat.mod_self]
    have hz : phase v (i.val+1) = phase v i.val + v i.val :=
      Finset.sum_range_succ v i.val
    rw [hh, hret] at hz
    simpa [phase] using hz

theorem simple_circuit_lift {n : Nat} (hn : 0 < n) (p : Fin n → V)
    (injective : Function.Injective p) (adj : V → V → Prop)
    (v : V → V → F) (s : F)
    (hadj : ∀ i, adj (p i) (p (next n hn i)))
    (hret : phase (weight hn p v) n = 0) :
    ∃ Q : Fin n → V × F, Function.Injective Q ∧
      ∀ i, adj (Q i).1 (Q (next n hn i)).1 ∧
        (Q (next n hn i)).2 = (Q i).2 + v (Q i).1 (Q (next n hn i)).1 := by
  refine ⟨lift hn p v s, ?_, ?_⟩
  · intro i j h
    exact injective (congrArg Prod.fst h)
  · intro i
    refine ⟨hadj i, ?_⟩
    simp only [lift, phase_next hn (weight hn p v) hret i, weight, dif_pos i.isLt]
    rw [add_assoc]

#print axioms phase_next
#print axioms simple_circuit_lift

end Mathproofs.AdditiveCircuitLift
