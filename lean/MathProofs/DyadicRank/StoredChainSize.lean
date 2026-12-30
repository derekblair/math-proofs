import MathProofs.DyadicRank.StoredChainStock

/-! The generation bound uses the number of arcs, never the
number of two-step walks. The fit estimate also covers an empty host. -/
namespace DyadicRank.StoredChain
open Route (Input)
open Tape.Ram (SimpleCode)
open Sieve.Pinned.Discovery (prepare keys_bound)
variable {n U : ℕ}

def bound (n e p : ℕ) := 3+2*n+e*(width p+7)+stock n e p

theorem generate_spec (N : Input n) (p : ℕ) :
    let P := generate N p
    SimpleCode P.code ∧ P.k+1 ≤ P.code.length ∧ P.code.length ≤ bound n (edges N) p := by
  obtain ⟨hs,he,hk⟩ := StoredBind.program_spec (table (prepare N).1 p) (body (prepare N).1 p)
    (table_simple _ _) (body_simple _ _)
  rw [body_size] at he
  refine ⟨hs,hk,he.trans_le ?_⟩
  rw [Nat.add_right_comm, bound]
  exact Nat.add_le_add (by omega) (table_size N p)

def rate (p : ℕ) := 3+(width p+7)+boxes p*(2+3*(3*p))

theorem fit (N : Input n) (p : ℕ) (hn : n+1 ≤ U) (he : Arena.entries N ≤ U) :
    bound n (edges N) p ≤ U*rate p := by
  have ha : edges N ≤ U := (keys_bound N).trans he
  have h₁ : 3+2*n ≤ U*3 := by omega
  have h₂ : 2*n ≤ U*2 := by omega
  have h₃ : 2*edges N+n ≤ U*3 := by omega
  refine (Nat.add_le_add (Nat.add_le_add h₁ (Nat.mul_le_mul_right (width p+7) ha))
    (Nat.mul_le_mul_left (boxes p) (Nat.add_le_add h₂ (Nat.mul_le_mul_right (3*p) h₃)))).trans_eq ?_
  unfold rate
  ring

end DyadicRank.StoredChain
