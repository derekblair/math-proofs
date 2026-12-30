import MathProofs.Erdos151.RamseyCover75

/-! A line of slope twelve at order 34. The improvement at a
seven leaves only the degree-eight cut with 66 edges below it. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V}

set_option maxHeartbeats 600000 in
theorem Thin.line128 (h : Thin A S 8) (n : S.card = 34) {v : V} (i : v ∈ S) :
    12*(neighborsIn A S v).card + 166 ≤
      mass A (dual A S v) + 2*((neighborsIn A S v).card * (neighborsIn A S v).card) +
        2*(if cut66 A S v then 1 else 0) := by
  have top := (h.away i).excludes ((active_inputs (V := V)).eight29 _)
  have size := dual_size (G := A) i
  have hi := h.deg i
  rcases (show (neighborsIn A S v).card = 5 ∨ (neighborsIn A S v).card = 6 ∨
      (neighborsIn A S v).card = 7 ∨ (neighborsIn A S v).card = 8 by omega) with d|d|d|d
  · have bound := DeepFloors.raised_floor h (by omega) i
    rw [show (dual A S v).card = 28 by omega,show DeepFloors.raised 28 = 93 by decide] at bound
    rw [d]
    omega
  · have := (h.away i).floor84 (by omega)
    rw [d]
    omega
  · have := h.seven76 n i d
    rw [d]
    omega
  have := h.cut25_at_seven i (by omega) (by omega)
  obtain ⟨_,even⟩ := mass_even A (dual A S v)
  unfold cut66
  rw [d]
  split <;> omega

theorem Thin.six_cuts66 (h : Thin A S 8) (n : S.card = 34) (m : mass A S = 256) :
    6 ≤ (S.filter (cut66 A S)).card := by
  have a := sum_le_sum (s := S) fun _ i => h.line128 n i
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter,n] at a
  rw [← rowsum_total] at a
  have eq := sum_congr (s₁ := S) rfl fun _ i => h.mass_split i
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at eq
  unfold mass at m
  change 6 ≤ (S.filter (fun v => cut66 A S v)).card
  omega

theorem Thin.bound129 (h : Thin A S 8) (n : S.card = 34)
    (exclude : ∀ v ∈ S, ¬ cut66 A S v) : 258 ≤ mass A S := by
  have low := h.floor128 n
  obtain ⟨_,even⟩ := mass_even A S
  by_contra! small
  have many := h.six_cuts66 n (by omega)
  obtain ⟨v,j⟩ := card_pos.mp (show 0 < (S.filter (cut66 A S)).card by omega)
  exact exclude v (mem_filter.mp j).1 (mem_filter.mp j).2

end Erdos151
