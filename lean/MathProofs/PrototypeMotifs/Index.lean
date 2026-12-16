import MathProofs.PrototypeMotifs.Eliminate

/-! Sparse generation of the two kinds of index used by the algorithm.
Record counts include duplicates before grouping. -/
namespace PrototypeMotifs
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [LinearOrder V] [Fintype V] {n d w : ℕ} (A : Fields V)

def pairs := univ.biUnion fun z => (A z) ×ˢ (A z)
def cells := ∑ z, (A z).card^2

theorem pair_iff (x y : V) : (x,y) ∈ pairs A ↔ Co A x y := by simp [pairs,Co]

theorem pair_count : (pairs A).card ≤ cells A := by
  unfold pairs
  refine card_biUnion_le.trans ?_
  simp [cells,sq]

theorem neighbors (S : Finset V) (x : V) :
    hood A S x = ((pairs A).filter fun p => p.1 = x ∧ p.2 ∈ S).image Prod.snd := by
  ext y
  simp [hood,pair_iff,and_comm]

theorem forward (w : ℕ) (x : V) :
    later A w x = ((pairs A).filter fun p =>
      p.1 = x ∧ rank A w x ≤ rank A w p.2).image Prod.snd := by
  ext y
  simp [later,pair_iff]

def tag (w : ℕ) (s : List (Tie V n)) (h : 0 < s.length) (x : V) : Code s.length w × V :=
  let c := code A w s h x
  (c,key s x c.1)

theorem group_bin (w : ℕ) (s : List (Tie V n)) (h : 0 < s.length) (f : V → ℤ)
    (c : Code s.length w) (v : V) :
    bin A w s h f c v = ∑ x ∈ univ.filter (fun x => tag A w s h x = (c,v)), f x := by
  rw [bin,sum_filter,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases e : code A w s h x = c <;> simp [tag,e]

/-- Scans of the pair stream for construction, peeling and expansion.
No stage after a failing test is executed. -/
def plan (A : Fields V) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (Fintype.card V + 1 + cells A) * (rounds (Fintype.card V)+2) * (4*w+1) +
      if ready A w then plan (grow A w) (advance w) n else 0

def planCap (d w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (1+d^2)*(4*w+1) + planCap (d*(4*w)) (advance w) n

def scale (N : ℕ) := (N+1)*(rounds N+2)

theorem plan_le (h : Fan A d) (w n : ℕ) :
    plan A w n ≤ scale (Fintype.card V) * planCap d w n := by
  induction n generalizing A d w with
  | zero => simp [plan,planCap]
  | succ n ih =>
    rw [plan,planCap,mul_add (scale _)]
    apply Nat.add_le_add
    · have p : cells A ≤ Fintype.card V * d^2 := by
        simpa [cells] using sum_le_sum (s := univ) (fun x _ => Nat.pow_le_pow_left (h x) 2)
      have q : Fintype.card V + 1 + cells A ≤ (Fintype.card V+1)*(1+d^2) := by
        rw [mul_add,mul_one]
        exact Nat.add_le_add le_rfl (p.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      rw [← mul_assoc (scale _),scale,mul_right_comm (Fintype.card V+1) (rounds _ + 2)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ q)
    · split
      next r => exact ih _ (h.compose r.2) _
      next => exact Nat.zero_le _

end
end PrototypeMotifs
