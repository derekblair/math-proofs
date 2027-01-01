import MathProofs.Erdos151.RamseyFloor127
import MathProofs.Erdos151.RamseyFloor84

/-! Two supporting lines at order 34. With 127 edges both types
of minimum cut are frequent, independently of any mark inventory. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V}

def cut75 (A : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  (neighborsIn A S v).card = 7 ∧ mass A (dual A S v) = 150

def cut66 (A : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  (neighborsIn A S v).card = 8 ∧ mass A (dual A S v) = 132

set_option maxHeartbeats 1000000 in
theorem Thin.lines127 (h : Thin A S 8) (n : S.card = 34) {v : V} (i : v ∈ S) :
    (10*(neighborsIn A S v).card + 180 ≤
      mass A (dual A S v) + 2*((neighborsIn A S v).card * (neighborsIn A S v).card) +
        2*(if cut75 A S v then 1 else 0)) ∧
    (14*(neighborsIn A S v).card + 150 ≤
      mass A (dual A S v) + 2*((neighborsIn A S v).card * (neighborsIn A S v).card) +
        2*(if cut66 A S v then 1 else 0)) := by
  have top := (h.away i).excludes ((active_inputs (V := V)).eight29 _)
  have size := dual_size (G := A) i
  have hi := h.deg i
  obtain ⟨c,even⟩ := mass_even A (dual A S v)
  unfold cut75 cut66
  rcases (show (neighborsIn A S v).card = 5 ∨ (neighborsIn A S v).card = 6 ∨
      (neighborsIn A S v).card = 7 ∨ (neighborsIn A S v).card = 8 by omega) with d|d|d|d
  · have bound := DeepFloors.raised_floor h (by omega) i
    rw [show (dual A S v).card = 28 by omega,show DeepFloors.raised 28 = 93 by decide] at bound
    rw [d]
    omega
  · have := (h.away i).floor84 (by omega)
    rw [d]
    omega
  · have := h.cut26_at_six i (by omega) (by omega)
    rw [d]
    split_ifs <;> omega
  have := h.cut25_at_seven i (by omega) (by omega)
  rw [d]
  split_ifs <;> omega

theorem Thin.cuts127 (h : Thin A S 8) (n : S.card = 34) (m : mass A S = 254) :
    12 ≤ (S.filter (cut75 A S)).card ∧ 10 ≤ (S.filter (cut66 A S)).card := by
  have a := sum_le_sum (s := S) fun _ i => (h.lines127 n i).1
  have b := sum_le_sum (s := S) fun _ i => (h.lines127 n i).2
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter,n] at a b
  rw [← rowsum_total] at a b
  have eq := sum_congr (s₁ := S) rfl fun _ i => h.mass_split i
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at eq
  unfold mass at m
  omega

end Erdos151
