import MathProofs.Erdos151.RamseyCuts128

/-! On 34 vertices without an eight leaving 66 edges, every five
costs seven further cuts at 67, and every six costs two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V}

def cut67 (A : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  (neighborsIn A S v).card = 8 ∧ mass A (dual A S v) = 134

set_option maxHeartbeats 600000 in
theorem Thin.line129 (h : Thin A S 8) (n : S.card = 34) {v : V} (i : v ∈ S)
    (cuts : (neighborsIn A S v).card = 8 → 134 ≤ mass A (dual A S v)) :
    14*(neighborsIn A S v).card + 152 +
        14*(if (neighborsIn A S v).card = 5 then 1 else 0) +
        4*(if (neighborsIn A S v).card = 6 then 1 else 0) ≤
      mass A (dual A S v) + 2*((neighborsIn A S v).card * (neighborsIn A S v).card) +
        2*(if cut67 A S v then 1 else 0) := by
  have top := (h.away i).excludes ((active_inputs (V := V)).eight29 _)
  have size := dual_size (G := A) i
  have hi := h.deg i
  unfold cut67
  rcases (show (neighborsIn A S v).card = 5 ∨ (neighborsIn A S v).card = 6 ∨
      (neighborsIn A S v).card = 7 ∨ (neighborsIn A S v).card = 8 by omega) with d|d|d|d
  · have := (active_inputs (V := V)).at28 (h.away i) (by omega)
    rw [d]
    split_ifs <;> omega
  · have := (h.away i).floor84 (by omega)
    rw [d]
    split_ifs <;> omega
  · have := h.seven76 n i d
    rw [d]
    split_ifs <;> omega
  have := cuts d
  obtain ⟨_,even⟩ := mass_even A (dual A S v)
  rw [d]
  split_ifs <;> omega

theorem Thin.many_cuts67 (h : Thin A S 8) (n : S.card = 34) (m : mass A S = 258)
    (cuts : ∀ v ∈ S, (neighborsIn A S v).card = 8 → 134 ≤ mass A (dual A S v)) :
    4 + 7*(S.filter fun v => (neighborsIn A S v).card = 5).card +
        2*(S.filter fun v => (neighborsIn A S v).card = 6).card ≤
      (S.filter (cut67 A S)).card := by
  have a := sum_le_sum (s := S) fun v i => h.line129 n i (cuts v i)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter,n] at a
  rw [← rowsum_total] at a
  have eq := sum_congr (s₁ := S) rfl fun _ i => h.mass_split i
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at eq
  unfold mass at m
  change 4 + 7*(S.filter fun v => (neighborsIn A S v).card = 5).card +
        2*(S.filter fun v => (neighborsIn A S v).card = 6).card ≤
      (S.filter (fun v => cut67 A S v)).card
  omega

end Erdos151
