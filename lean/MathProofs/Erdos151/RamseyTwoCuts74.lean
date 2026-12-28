import MathProofs.Erdos151.RamseyDeepFloors

/-! The line of slope ten fails only at a seven leaving 74 edges.
At 126 edges there must be at least two such vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V}

def cut74 (A : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  (neighborsIn A S v).card = 7 ∧ mass A (dual A S v) = 148

set_option maxHeartbeats 800000 in
theorem Thin.line74 (h : Thin A S 8) (n : S.card = 34) {v : V} (i : v ∈ S) :
    10*(neighborsIn A S v).card + 178 ≤
      mass A (dual A S v) + 2*((neighborsIn A S v).card * (neighborsIn A S v).card) +
        2*(if cut74 A S v then 1 else 0) := by
  have top := (h.away i).excludes ((active_inputs (V := V)).eight29 _)
  have size := dual_size (G := A) i
  have bound := DeepFloors.raised_floor h (by omega) i
  have q : (dual A S v).card = 33 - (neighborsIn A S v).card := by omega
  rw [q] at bound
  obtain ⟨c,even⟩ := mass_even A (dual A S v)
  have line (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 8) :
      10*d + 178 ≤ 2*DeepFloors.raised (33-d) + 2*(d*d) +
        2*(if d = 7 then 1 else 0) := by
    interval_cases d <;> decide
  have t := line _ (by omega) (h.deg i)
  unfold cut74
  by_cases seven : (neighborsIn A S v).card = 7
  · rw [seven,show DeepFloors.raised (33-7) = 74 by decide] at bound
    rw [seven]
    split <;> omega
  rw [if_neg seven] at t
  omega

theorem Thin.two_cuts74 (h : Thin A S 8) (n : S.card = 34) (m : mass A S = 252) :
    2 ≤ (S.filter (cut74 A S)).card := by
  have total := sum_le_sum (s := S) fun _ i => h.line74 n i
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter,n] at total
  rw [← rowsum_total] at total
  have eq := sum_congr (s₁ := S) rfl fun _ i => h.mass_split i
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at eq
  unfold mass at m
  omega

end Erdos151
