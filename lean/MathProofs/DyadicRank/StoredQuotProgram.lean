import MathProofs.DyadicRank.StoredQuotValue
import MathProofs.DyadicRank.StoredQuotSize

/-! No rank advice, field table or walk reference is used by this
generator. Its length bound is in terms of the measured expansion. -/
namespace DyadicRank.StoredQuot
open Tape.Formula Tape.Ram
open Route (Input)
open MomentTwin (Maps)
open Sieve.Pinned (coefficient)
open Sieve.Pinned.Discovery (prepare)
variable {n p : ℕ}

theorem simple (N : Input n) (C : Maps n) (p : ℕ) : SimpleFormula (main N C p) := by
  let b := (prepare N).1
  let c := (restrict N C.right).1
  refine ⟨(collect_simple_iff id ((reps C.left).flatMap (jobs p b c))).mpr ?_,
    (collect_simple_iff (correction p b) (List.finRange n)).mpr ?_,Or.inr (Or.inr rfl)⟩
  · intro f hf
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hf
    rw [jobs] at hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact (piece_spec (p := p) (.inr (false,x)) (.inr (true,y)) _
      (bucket_spec' N C.right x y).1).1
  · intro x _
    exact (piece_spec (p := p) (.inl (.inl false,x)) (.inl (.inl true,x)) _
      (back_spec N x).1).1

def bound (n e H p : ℕ) := 8*n+7+(2*H+e+n)*coefficient p

theorem generate_spec (N : Input n) (p : ℕ) :
    let P := generate N p
    SimpleCode P.code ∧ P.k+1 ≤ P.code.length ∧
      P.code.length ≤ bound n (Arena.entries N) (count N (labels N)) p := by
  let C := labels N
  obtain ⟨hs,he,hk⟩ := StoredBind.program_spec (sums C p) (main N C p)
    (sums_simple C p) (simple N C p)
  refine ⟨hs,hk,he.trans_le ?_⟩
  rw [sums_size]
  exact (Nat.add_le_add_right (Nat.add_le_add_right (main_size N C p) _) _).trans_eq
    (by unfold bound C; ring)

def rate (p : ℕ) := 8+4*coefficient p

theorem fit {e H U : ℕ} (p : ℕ) (hn : n+1 ≤ U) (he : e ≤ U) (hh : H ≤ U) :
    bound n e H p ≤ U*rate p := by
  have h₁ : 8*n+7 ≤ U*8 := by omega
  have h₂ : 2*H+e+n ≤ U*4 := by omega
  exact (Nat.add_le_add h₁ (Nat.mul_le_mul_right (coefficient p) h₂)).trans_eq
    (by unfold rate; ring)

end DyadicRank.StoredQuot
