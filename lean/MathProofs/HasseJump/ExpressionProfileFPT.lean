import MathProofs.HasseJump.ExpressionNeighborhoods
import MathProofs.HasseJump.ExpressionProfileQueries

/-! # Uniform discovery from the order without a supplied partition -/

namespace HasseJump.Clique.Search.Profiles
open HasseTreedepth Param Slots.Syntax

def byDiversity : Parameterized where
  I := Poset
  size := fun p => p.code.N
  param := diversity

variable {M : CostModel} {B : Type} [Code B] {d : Bool} {f : Poset → B}

theorem by_neighborhoods (h : Within M (budget d) f) :
    ∃ t, M.Runs f t ∧ FPTBound byDiversity (fun p => t p + csize (f p)) := by
  obtain ⟨⟨t,run,a⟩,b⟩ := h
  obtain ⟨C,e,le⟩ := a.add b
  let A := fun r => capacity (r*2) (r*2+1)
  refine ⟨t,run,fun r => C * (A r + 1)^e,e,?_⟩
  change ∀ p : Poset, t p + csize (f p) ≤ C * (A (diversity p)+1)^e * (p.code.N+1)^e
  intro p
  have r := classes_le p
  have k := (width_le d p).trans (Nat.succ_le_succ r)
  have cap : capacity (quotient p).code.N (width d p) ≤ A (diversity p) := by
    refine (Coded.capacity_mono k).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) r)
  have big : budget d p + 1 ≤ (A (diversity p)+1) * (p.code.N+1) := by
    rw [budget,Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  rw [Nat.mul_assoc,← mul_pow]
  exact (le p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left big _))

theorem discover_fpt (M : CostModel) (d : Bool) :
    ∃ t, M.Runs (discover d) t ∧
      FPTBound byDiversity (fun p => t p + csize (discover d p)) :=
  by_neighborhoods (discover_time M d)

/-- The degree of the machine bound is fixed before any family condition.
For fixed palette, logarithmically many profiles can still be affordable. -/
theorem palette_power (h : Within M (budget d) f) :
    ∃ (t : Poset → ℕ) (e : ℕ), M.Runs f t ∧
      ∀ g : ℕ → ℕ, ∀ a : ℕ, ∃ b : ℕ → ℕ, ∀ p : Poset,
        (width d p + 1)^(quotient p).code.N ≤ g (width d p) * (p.code.N+1)^a →
        t p + csize (f p) ≤ b (width d p) * (p.code.N+1)^((a+1)*e) := by
  obtain ⟨⟨t,run,x⟩,y⟩ := h
  obtain ⟨C,e,le⟩ := x.add y
  refine ⟨t,e,run,fun g a => ⟨fun k => C * (g k * 2^(k*k) + 1)^e,fun p ok => ?_⟩⟩
  let k := width d p
  let n := p.code.N + 1
  have hi : (k+1)^(quotient p).code.N ≤ g k * n^(a+1) :=
    ok.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  have hn : n ≤ n^(a+1) := by
    calc
      n = n^1 := (pow_one _).symm
      _ ≤ n^(a+1) := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_pos _)
  have lim : budget d p + 1 ≤ (g k * 2^(k*k) + 1) * n^(a+1) := by
    rw [budget,capacity,Nat.add_assoc,Nat.add_mul,Nat.one_mul,
      Nat.mul_right_comm (g k) (2^(k*k))]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hi) hn
  rw [pow_mul n (a+1) e,Nat.mul_assoc,← mul_pow]
  exact (le p).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim _))

end HasseJump.Clique.Search.Profiles
