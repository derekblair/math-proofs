import MathProofs.DyadicRank.MomentTwinLabels
import MathProofs.DyadicRank.MomentTwinTranspose

/-! Sum exact node counts for the construction and lookup passes.
Include two traversals of the key bits and one label write per row. -/
noncomputable section
namespace DyadicRank.MomentTwin
open Finset
open Batch (bits)
open Route (Input)
variable {n : ℕ}

theorem dictionary_cost (A : Input n) (xs : List (Fin n)) :
    (dictionary A xs).2 = (xs.map fun x => (code (A x)).length+1).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [dictionary,ih,(Dict.costs x (code (A x)) (dictionary A xs).1).2,
      List.map_cons,List.sum_cons]
    exact Nat.add_comm _ _

def nameFee (A : Input n) :=
  let t := dictionary A (List.finRange n)
  t.2 + (∑ x, (Dict.lookup (code (A x)) t.1).2) +
    2*(Arena.entries A*bits n) + n*(bits n+1)

def namePrice (n e h : ℕ) := (e*h+n)+(e*h+n)+2*(e*h)+n*(h+1)

theorem nameFee_eq (A : Input n) : nameFee A = namePrice n (Arena.entries A) (bits n) := by
  have he (x : Fin n) : (Dict.lookup (code (A x)) (dictionary A (List.finRange n)).1).2 =
      (code (A x)).length+1 := (Dict.costs x _ _).1
  dsimp only [nameFee]
  rw [dictionary_cost,← List.sum_toFinset _ (List.nodup_finRange n),Sieve.Pinned.Discovery.ids]
  simp only [he,code_length,sum_add_distrib,← Finset.sum_mul,sum_const,card_univ,
    Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_one,namePrice,Arena.entries]

theorem nameFee_le {A : Input n} {e : ℕ} (he : Arena.entries A ≤ e) :
    nameFee A ≤ namePrice n e (bits n) := by
  rw [nameFee_eq]
  unfold namePrice
  gcongr

end DyadicRank.MomentTwin
