import MathProofs.DyadicRank.StoredQuotMass
import MathProofs.DyadicRank.StoredQuotBody

/-! Bound each row by its restricted incidences, and the entire
diagonal by the input mass plus one header per vertex. -/
namespace DyadicRank.StoredQuot
open Finset Tape.Formula
open MomentTwin (Maps)
open Route (Input)
open Sieve.Pinned (coefficient)
open Sieve.Pinned.Discovery (prepare keys keys_bound ids)
variable {n : ℕ}

theorem jobs_size (N : Input n) (C : Maps n) (p : ℕ) (x : Fin n) :
    let b := (prepare N).1
    let c := (restrict N C.right).1
    ((jobs p b c x).map fun f => f.size+1).sum ≤
      2*(Sieve.Pinned.Discovery.expand (keys c) (keys b x)).length * coefficient p := by
  let es := Sieve.Pinned.Discovery.expand (keys (restrict N C.right).1) (keys (prepare N).1 x)
  simp only [jobs,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (touch N C.right x).1]
  refine le_trans ?_ (Nat.mul_le_mul_right (coefficient p) (payload_mass x es))
  rw [sum_mul]
  exact sum_le_sum fun y _ => (piece_spec (p := p) (.inr (false,x)) (.inr (true,y))
    _ (bucket_spec' N C.right x y).1).2

theorem diagonal_size (N : Input n) (p : ℕ) :
    (collect (correction p (prepare N).1) (List.finRange n)).size ≤
      1+(Arena.entries N+n)*coefficient p := by
  rw [size_collect,← List.sum_toFinset _ (List.nodup_finRange n),ids]
  apply Nat.add_le_add_left
  have h : (∑ x, ((back (prepare N).1 x).length+1)) ≤ Arena.entries N+n := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one]
    have he (x : Fin n) : (back (prepare N).1 x).length ≤ (keys (prepare N).1 x).length :=
      List.length_filter_le _ _
    exact Nat.add_le_add_right ((sum_le_sum fun x _ => he x).trans (keys_bound N)) _
  refine le_trans ?_ (Nat.mul_le_mul_right (coefficient p) h)
  rw [sum_mul]
  exact sum_le_sum fun x _ => (piece_spec (p := p) (.inl (.inl false,x)) (.inl (.inl true,x))
    _ (back_spec N x).1).2

theorem main_size (N : Input n) (C : Maps n) (p : ℕ) :
    (main N C p).size ≤ 5+(2*count N C+Arena.entries N+n)*coefficient p := by
  let b := (prepare N).1
  let c := (restrict N C.right).1
  have hu : (collect id ((reps C.left).flatMap (jobs p b c))).size ≤
      1+2*count N C*coefficient p := by
    rw [size_collect,reduce_rows _ _ _ (reps_spec _).1]
    apply Nat.add_le_add_left
    have hc := sum_le_sum (s := (reps C.left).toFinset) (fun x _ => jobs_size N C p x)
    rw [← sum_mul,← mul_sum,expansion] at hc
    exact hc
  have hd : (collect (correction p b) (List.finRange n)).size ≤
      1+(Arena.entries N+n)*coefficient p := diagonal_size N p
  change (collect id ((reps C.left).flatMap (jobs p b c))).size +
    ((collect (correction p b) (List.finRange n)).size + 1 + 1) + 1 ≤ _
  rw [Nat.add_assoc (2*count N C),Nat.add_mul]
  omega

end DyadicRank.StoredQuot
