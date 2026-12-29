import MathProofs.DyadicRank.StoredCoverProgram

/-! The augmented count pays for all touched cells and their
entire lists. The larger collision arity affects a parameter only. -/
namespace DyadicRank.StoredCover
open Finset Tape.Formula Tape.Ram
open StoredQuot (reps reps_spec restrict reduce_rows expansion labels count)
open MomentTwin (Maps)
open Route (Input)
open Sieve.Pinned.Discovery (prepare keys)
variable {n : ℕ}

theorem jobs_size (B : Input n) (C : Maps n) (p : ℕ) (x : Fin n) :
    let b := (prepare B).1
    let c := (restrict B C.right).1
    ((jobs C p b c x).map fun f => f.size+1).sum ≤
      2*(Sieve.Pinned.Discovery.expand (keys c) (keys b x)).length * factor p := by
  let es := Sieve.Pinned.Discovery.expand (keys (restrict B C.right).1) (keys (prepare B).1 x)
  simp only [jobs,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (touch B C.right x).1]
  refine le_trans ?_ (Nat.mul_le_mul_right (factor p) (payload_mass es))
  rw [sum_mul]
  exact sum_le_sum fun y _ =>
    (choice_spec (prepare B).1 C p x y _ (bucket_spec' B C.right x y).1).2

theorem body_spec (B : Input n) (C : Maps n) (p : ℕ) :
    SimpleFormula (body B C p) ∧ (body B C p).size ≤ 1+2*count B C*factor p := by
  let b := (prepare B).1
  let c := (restrict B C.right).1
  constructor
  · refine (collect_simple_iff id ((reps C.left).flatMap (jobs C p b c))).mpr ?_
    intro f hf
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hf
    rw [jobs] at hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact (choice_spec b C p x y _ (bucket_spec' B C.right x y).1).1
  · rw [body,size_collect,reduce_rows _ _ _ (reps_spec _).1]
    apply Nat.add_le_add_left
    have hc := sum_le_sum (s := (reps C.left).toFinset) (fun x _ => jobs_size B C p x)
    rw [← sum_mul,← mul_sum,expansion] at hc
    exact hc

def visits (N : Input n) := count (loops N) (labels (loops N))

theorem generate_spec (N : Input n) (p : ℕ) :
    let P := generate N p
    SimpleCode P.code ∧ P.k+1 ≤ P.code.length ∧
      P.code.length ≤ 8*n+3+2*visits N*factor p := by
  let B := loops N
  let C := labels B
  obtain ⟨hs,hl⟩ := body_spec B C p
  obtain ⟨ha,he,hk⟩ := StoredBind.program_spec (StoredQuot.sums C p) (body B C p)
    (StoredQuot.sums_simple C p) hs
  refine ⟨ha,hk,he.trans_le ?_⟩
  rw [StoredQuot.sums_size]
  exact (Nat.add_le_add_right (Nat.add_le_add_right hl _) _).trans_eq
    (by unfold visits; dsimp only [B,C]; ring)

end DyadicRank.StoredCover
