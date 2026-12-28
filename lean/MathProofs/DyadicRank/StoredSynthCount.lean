import MathProofs.DyadicRank.StoredSynthDispatch
import MathProofs.DyadicRank.StoredFastScreen

/-! The discovery fee is shared. Count complete candidate tests
separately across the requested primes. This is an exponential
upper bound even when the winning tape is short. -/
namespace DyadicRank.StoredSynth
open Radix
open MomentLocal (quota)
open StoredFast (coefficient)
variable {n p r : ℕ} {N : Fin n → List (Fin n)}

theorem trials_mono (s : ℕ) : Monotone (trials s) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [trials]
  exact Nat.le_add_right _ _

def tests (N : Fin n → List (Fin n)) (p L : ℕ) (qs : List ℕ) :=
  let c := chooseCode (baseline N p) L
  (qs.map fun q => (c q).2).sum

theorem tests_zero (d b : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (hw : Sieve.Pinned.walks N ≤ quota n (Arena.entries N) r p) (qs : List ℕ) :
    tests N p (quota n (Arena.entries N) r p * coefficient d p b) qs = 0 := by
  unfold tests
  rw [no_search d b hr hp hw]
  dsimp only
  rw [List.map_const',List.sum_replicate,smul_eq_mul,Nat.mul_zero]

theorem tests_bound (N : Fin n → List (Fin n)) (p L : ℕ) (qs : List ℕ)
    (h : ∀ q ∈ qs, Nat.Prime q) :
    tests N p L qs ≤ qs.length*trials ((2+p)*n) (ceiling n p) := by
  let c := chooseCode (baseline N p) L
  have ht : ∀ x ∈ qs.map (fun q => (c q).2), x ≤ trials ((2+p)*n) (ceiling n p) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    letI : NeZero q := ⟨(h q hq).ne_zero⟩
    obtain ⟨_,_,_,hk,hc,_⟩ := generate_spec (q := q) N p
    dsimp only [c,chooseCode]
    split
    · exact Nat.zero_le _
    · exact hc.trans (trials_mono _ hk)
  exact (List.sum_le_length_nsmul _ _ ht).trans_eq (by rw [List.length_map,smul_eq_mul])

end DyadicRank.StoredSynth
