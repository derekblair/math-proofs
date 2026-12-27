import MathProofs.Erdos151.RamseyFloor39
import MathProofs.Erdos151.RamseyTripleWalks

/-! Round each neighbor's deficit before summing it. At 126 edges
the closed deletions give a second constraint on degrees five and six.
Together the two constraints allow at most eight marks above two. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

def rounded (d : ℕ) := (9-d)/2
def needed (d : ℕ) := if d = 5 then 4 else if d = 6 then 3 else 2

theorem rounded_row_lower (h : Thin A univ 8) (m : mass A univ = 252)
    (x : Point) (i : x ∈ univ) :
    needed (neighborsIn A univ x).card ≤
      ∑ y ∈ neighborsIn A univ x, rounded (neighborsIn A univ y).card := by
  have table : ∀ d ≤ 8, 5 ≤ d → 4 * needed d + 250 ≤
      16*d + 2*DeepFloors.raised (33-d) := by decide +kernel
  have size : 33 - (neighborsIn A univ x).card = (dual A univ x).card := by
    have t := dual_size (G := A) i
    rw [card_univ,Fintype.card_fin] at t
    omega
  have line := table _ (h.deg i) (min_five h x)
  rw [size] at line
  have low := DeepFloors.raised_floor h (by simp) i
  have split := h.mass_split i
  have each (y) (_ : y ∈ neighborsIn A univ x) :
      8 ≤ 2*rounded (neighborsIn A univ y).card + (neighborsIn A univ y).card := by
    unfold rounded
    omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at total
  unfold rowsum at split
  omega

theorem rounded_budget (h : Thin A univ 8) (m : mass A univ = 252) :
    (∑ x, needed (neighborsIn A univ x).card) ≤
      ∑ x, (neighborsIn A univ x).card * rounded (neighborsIn A univ x).card := by
  have total := sum_le_sum (rounded_row_lower h m)
  rw [TripleWalks.by_middle] at total
  exact total

private theorem mark_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    13*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) + d*rounded d + 7*d ≤
      needed d + 2*cutCost d + 80 := by decide +kernel

set_option maxHeartbeats 800000 in
theorem rounded126 (h : Rows A L) (m : mass A univ = 252) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≤ 76 := by
  have each (x : Point) (u : x ∈ univ) :
      13*((L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0)) +
        (neighborsIn A univ x).card * rounded (neighborsIn A univ x).card +
        7*(neighborsIn A univ x).card ≤
      needed (neighborsIn A univ x).card + 2*cutCost (neighborsIn A univ x).card + 80 := by
    have low := min_five h.thin x
    have cap := h.degree x
    simp only [mem_once]
    exact mark_table (L x).card (by omega) _ (h.thin.deg u) low cap
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have budget := cut_budget h
  have second := rounded_budget h.thin m
  unfold mass at m budget
  omega

def SparseAfterRounding : Prop :=
  SparseWithMass fun m t p s => (deficitPass m t p s ∧ (m = 252 → s = 39 → 2*t+p = 29)) ∧
    (m = 252 → s+2*t+p ≤ 76)

set_option synthInstance.maxSize 2048 in
theorem SparseAfterRounding.reduce (test : SparseAfterRounding) : SparseAfterFloor39 := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,fun m => rounded126 (of_layer r ok) (r.mass_eq.trans m)⟩)

end Erdos151.MarkSums
