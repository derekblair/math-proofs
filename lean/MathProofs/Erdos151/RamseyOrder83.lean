import MathProofs.Erdos151.RamseyCut83
import MathProofs.Erdos151.RamseyActiveInputs
import MathProofs.Erdos151.RamseyTwentyTwo

/-! At 83 edges on 27 vertices, a vertex of degree four
uses ten of fourteen units above the deletion line. Its neighbors
use at least four more. All its nonneighbors have degree at least six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open ActiveCuts.RowMasks.CutSearch ActiveCuts.RowMasks.CutSearch.PackedCuts

variable {V : Type} [Fintype V] {A : SimpleGraph V} {S : Finset V} {z x : V}

namespace Order83

def floor (d : ℕ) : ℕ := if d = 4 then 61 else if d = 5 then 53 else if d = 6 then 46 else 38

set_option maxHeartbeats 2000000 in
theorem cuts (h : Thin A S 7) (n : S.card = 27) (m : mass A S = 166) (i : z ∈ S) :
    4 ≤ (neighborsIn A S z).card ∧
    2 * floor (neighborsIn A S z).card ≤ mass A (dual A S z) := by
  have top := (h.away i).excludes (ramsey_seven23 _)
  have := dual_size (G := A) i
  have high := h.deg i
  obtain ⟨c,size⟩ := mass_even A (dual A S z)
  have base := FloorCascade.atSix tight_six_floors (h.away i)
  refine ⟨by omega,?_⟩
  by_contra! small
  rcases (show (neighborsIn A S z).card = 4 ∨ (neighborsIn A S z).card = 5 ∨
      (neighborsIn A S z).card = 6 ∨ (neighborsIn A S z).card = 7 by omega) with d|d|d|d
  · have limit := floor22 (h.away i) (by omega)
    rw [d,show floor 4 = 61 by decide] at small
    exact block83_22_60.exclude covered22_60 h i d (by omega) (by omega) (by omega)
  · rw [d,show floor 5 = 53 by decide] at small
    rw [show (dual A S z).card = 21 by omega,show FloorCascade.six 21 = 51 by decide] at base
    by_cases eq : c = 51
    · exact block83_21_51.exclude covered21_51 h i d (by omega) (by omega) (by omega)
    exact block83_21_52.exclude covered21_52 h i d (by omega) (by omega) (by omega)
  · rw [d,show floor 6 = 46 by decide] at small
    rw [show (dual A S z).card = 20 by omega,show FloorCascade.six 20 = 44 by decide] at base
    by_cases eq : c = 44
    · have no : Forbidden V 27 83 6 44 :=
        via_window (q := 20) rfl (by decide) (by decide) (by decide) (by decide)
      exact no h n m.le z i d (by omega)
    exact block83_20_45.exclude covered20_45 h i d (by omega) (by omega) (by omega)
  rw [d,show floor 7 = 38 by decide] at small
  rw [show (dual A S z).card = 19 by omega,show FloorCascade.six 19 = 37 by decide] at base
  exact block83_19_37.exclude covered19_37 h i d (by omega) (by omega) (by omega)

def cost (d : ℕ) := if d = 4 then 10 else if d = 5 then 2 else 0

theorem budget (h : Thin A S 7) (n : S.card = 27) (m : mass A S = 166) :
    (∑ v ∈ S, cost (neighborsIn A S v).card) ≤ 14 := by
  have line (d : ℕ) (lo : 4 ≤ d) (hi : d ≤ 7) :
      10*d + 104 + cost d ≤ 2 * floor d + 2 * (d*d) := by
    interval_cases d <;> decide
  have each (v) (j : v ∈ S) :
      10*(neighborsIn A S v).card + 104 + cost (neighborsIn A S v).card ≤
        mass A (dual A S v) + 2*((neighborsIn A S v).card * (neighborsIn A S v).card) := by
    obtain ⟨lo,bound⟩ := cuts h n m j
    exact (line _ lo (h.deg j)).trans (Nat.add_le_add_right bound _)
  have total := sum_le_sum each
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,n] at total
  rw [← rowsum_total] at total
  have eq := sum_congr (s₁ := S) rfl fun _ j => h.mass_split j
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,n,m] at eq
  unfold mass at m
  omega

end Order83
open Order83

theorem Thin.low83 (h : Thin A S 7) (n : S.card = 27) (m : mass A S = 166)
    (i : z ∈ S) (d : (neighborsIn A S z).card ≤ 4) (j : x ∈ dual A S z) :
    6 ≤ (neighborsIn A S x).card := by
  obtain ⟨low,bound⟩ := cuts h n m i
  have four := Nat.le_antisymm d low
  rw [four,show Order83.floor 4 = 61 by decide] at bound
  have small := h.mass_split i
  have charge (v) (k : v ∈ neighborsIn A S z) :
      12 ≤ cost (neighborsIn A S v).card + 2*(neighborsIn A S v).card := by
    have := (cuts h n m (mem_neighbors.mp k).1).1
    unfold cost
    split_ifs <;> omega
  have need := sum_le_sum charge
  rw [sum_const,smul_eq_mul,four,sum_add_distrib,← mul_sum,← rowsum] at need
  obtain ⟨a,b,c⟩ := mem_dual.mp j
  have out : z ∉ neighborsIn A S z := fun u => (mem_neighbors.mp u).2.ne rfl
  have away : x ∉ insert z (neighborsIn A S z) :=
    fun u => c (mem_neighbors.mp ((mem_insert.mp u).resolve_left b)).2
  have pay := (sum_le_sum_of_subset (f := fun v => cost (neighborsIn A S v).card)
    (insert_subset a (insert_subset i (show neighborsIn A S z ⊆ S from filter_subset _ _)))).trans
    (budget h n m)
  rw [sum_insert away,sum_insert out,four,show cost 4 = 10 by decide] at pay
  have := (cuts h n m a).1
  have zero : cost (neighborsIn A S x).card = 0 := by omega
  unfold cost at zero
  split_ifs at zero <;> omega

end Erdos151
