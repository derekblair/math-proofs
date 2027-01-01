import MathProofs.Erdos151.RamseyOrder83
import MathProofs.Erdos151.RamseyForceBudget
import MathProofs.Erdos151.RamseyForced83

/-! The additional cut at degree seven permits a line of slope
twelve. Only six units remain above it. Four are required for
degree five and fourteen for degree four. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open ActiveCuts.RowMasks.CutSearch ActiveCuts.RowMasks.CutSearch.PackedCuts

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V} {v : V}

namespace Order83

set_option maxHeartbeats 2000000 in
theorem at_seven (h : Thin A S 7) (n : S.card = 27) (m : mass A S = 166)
    (i : v ∈ S) (d : (neighborsIn A S v).card = 7) :
    78 ≤ mass A (dual A S v) := by
  have low := (cuts h n m i).2
  rw [d,show floor 7 = 38 by decide] at low
  have := dual_size (G := A) i
  obtain ⟨_,even⟩ := mass_even A (dual A S v)
  by_contra! bad
  exact forced83_19_38.exclude covered19_38 h i d (by omega) (by omega) (by omega)

theorem steep (h : Thin A S 7) (n : S.card = 27) (m : mass A S = 166)
    (i : v ∈ S) :
    12*(neighborsIn A S v).card + 92 +
      14*(if (neighborsIn A S v).card = 4 then 1 else 0) +
      4*(if (neighborsIn A S v).card = 5 then 1 else 0) ≤
      mass A (dual A S v) + 2*((neighborsIn A S v).card * (neighborsIn A S v).card) := by
  have line (d : ℕ) (lo : 4 ≤ d) (hi : d ≤ 7) :
      12*d + 92 + 14*(if d = 4 then 1 else 0) + 4*(if d = 5 then 1 else 0) ≤
        2*(if d = 7 then 39 else floor d) + 2*(d*d) := by
    interval_cases d <;> decide
  obtain ⟨lo,b⟩ := cuts h n m i
  refine (line _ lo (h.deg i)).trans (Nat.add_le_add_right ?_ _)
  split
  · exact at_seven h n m i (by assumption)
  exact b

end Order83

theorem Thin.rare83 (h : Thin A S 7) (n : S.card = 27) (m : mass A S = 166) :
    (∀ z ∈ S, 5 ≤ (neighborsIn A S z).card) ∧
    (S.filter fun z => (neighborsIn A S z).card = 5).card ≤ 1 := by
  have total := sum_le_sum (s := S) fun _ i => Order83.steep h n m i
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter,n] at total
  rw [← rowsum_total] at total
  have eq := sum_congr (s₁ := S) rfl fun _ j => h.mass_split j
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at eq
  unfold mass at m
  refine ⟨?_,by omega⟩
  intro z i
  have lo := (Order83.cuts h n (show mass A S = 166 from m) i).1
  by_contra! low
  have pos := card_pos.mpr (show (S.filter fun x => (neighborsIn A S x).card = 4).Nonempty
    from ⟨z,mem_filter.mpr ⟨i,by omega⟩⟩)
  omega

end Erdos151
