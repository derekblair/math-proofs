import MathProofs.DyadicRank.Paths
import MathProofs.DyadicRank.StoredQuotBody

/-! Enumerate coordinate choices in lexicographic order. The empty
tuple is present even at width zero. Nonempty tuples at width zero
contribute no terms. -/
namespace DyadicRank.StoredBuild
open Finset
open Sieve.Pinned.Discovery (ids)

def tuples (R : ℕ) : (j : ℕ) → List (Fin j → Fin R)
  | 0 => [Fin.elim0]
  | j+1 =>
    let xs := tuples R j
    (List.finRange R).flatMap fun i => xs.map fun g => Fin.cons i g

theorem tuples_sum {K : Type} [AddCommMonoid K] (R j : ℕ) (f : (Fin j → Fin R) → K) :
    ((tuples R j).map f).sum = ∑ i, f i := by
  induction j with
  | zero =>
    let e : Fin 0 → Fin R := Fin.elim0
    have he (i : Fin 0 → Fin R) : i = e := funext fun k => Fin.elim0 k
    rw [sum_eq_single_of_mem e (mem_univ _) (fun i _ h => (h (he i)).elim)]
    simp [tuples,e]
  | succ j ih =>
    rw [tuples,StoredQuot.reduce_rows _ _ _ (List.nodup_finRange R),ids,sum_tuples]
    refine sum_congr rfl fun i _ => ?_
    rw [List.map_map]
    exact ih (fun g => f (Fin.cons i g))

theorem tuples_length (R j : ℕ) : (tuples R j).length = R^j := by
  simpa only [List.map_const',List.sum_replicate,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,Nat.nsmul_eq_mul,mul_one] using tuples_sum R j (fun _ => (1 : ℕ))

end DyadicRank.StoredBuild
