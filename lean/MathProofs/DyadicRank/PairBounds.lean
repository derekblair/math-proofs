import MathProofs.DyadicRank.PairFormula

/-! Length in terms of the retained two-step incidences and a uniform
cubic bound. The forward scratch offset is independent of host size. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Finset Tape.Formula
variable {n : ℕ}

def volume (N : Fin n → List (Fin n)) (p : ℕ) :=
  ∑ t ∈ eligible N p, ((allowed N t.1 t.2).card+1)

def coefficient (p : ℕ) := factor p 2 + 7

theorem circuit_size (N : Fin n → List (Fin n)) (p : ℕ) :
    (circuit N p).size ≤ 1+volume N p*coefficient p := by
  rw [circuit,size_gather,volume,sum_mul]
  apply Nat.add_le_add_left
  refine sum_le_sum fun t _ => ?_
  have h := size_inject (allowed N t.1 t.2) p 2 (middleInputs n p) (fun _ _ => le_rfl)
  simp only [pairFormula,size,coefficient,Nat.mul_add]
  omega

theorem volume_le (N : Fin n → List (Fin n)) (p : ℕ) :
    volume N p ≤ n*n*(n+1) := by
  unfold volume
  have he : (eligible N p).card ≤ n*n := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using card_le_univ (eligible N p)
  calc
    _ ≤ ∑ _t ∈ eligible N p, (n+1) := by
      refine sum_le_sum fun t _ => Nat.succ_le_succ ?_
      simpa only [Fintype.card_fin] using card_le_univ (allowed N t.1 t.2)
    _ ≤ _ := by
      rw [sum_const,Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ he

theorem circuit_peak (N : Fin n → List (Fin n)) (p : ℕ) :
    (circuit N p).peak ≤ 3*p+2 := by
  unfold circuit
  refine peak_gather _ _ (3*p+1) ?_
  intro t
  have h := peak_inject (allowed N t.1 t.2) p 0 (middleInputs n p) (fun _ _ => le_rfl)
  simp only [pairFormula,peak]
  omega

theorem circuit_cost {R : Type} [CommRing R] (N : Fin n → List (Fin n)) (p : ℕ)
    (v : Role p × Fin n → R) :
    ((circuit N p).all v).2 ≤ 5*(1+n*n*(n+1)*coefficient p) :=
  (all_cost _ _).trans (Nat.mul_le_mul_left _ ((circuit_size N p).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (volume_le N p)) _)))

end DyadicRank.Sieve.Pinned
