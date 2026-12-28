import MathProofs.Erdos151.RamseySixSeven
import MathProofs.Erdos151.RamseyTight83

/-! Charge each two-step walk by the deficit of its last vertex.
At a degree-six deletion leaving 83 edges, at most one surviving
vertex can contribute more than the indicator of degree seven. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {x : Point}

def loss (A : SimpleGraph Point) (z : Point) := 8 - (neighborsIn A univ z).card

theorem around (h : Thin A univ 8) (y : Point) :
    (∑ z ∈ neighborsIn A univ y, loss A z) + rowsum A univ y =
      (neighborsIn A univ y).card * 8 := by
  unfold rowsum loss
  rw [← sum_add_distrib]
  have eq (z) (_ : z ∈ neighborsIn A univ y) :
      8 - (neighborsIn A univ z).card + (neighborsIn A univ z).card = 8 :=
    Nat.sub_add_cancel (h.deg (mem_univ z))
  rw [sum_congr rfl eq,sum_const,smul_eq_mul]

private theorem endpoint : ∀ d ≤ 8, ∀ r ≤ d, 5 ≤ r →
    (d-r)*(8-d) ≤ (if d = 7 then 1 else 0) + 2*(if r = 5 then 1 else 0) :=
  by decide +kernel

set_option maxHeartbeats 800000 in
theorem sevens_needed (h : Thin A univ 8) (d : (neighborsIn A univ x).card = 6)
    (cut : mass A (dual A univ x) = 166) :
    1782 ≤ 7 * mass A univ + 2 * (sevens A).card := by
  have n : (dual A univ x).card = 27 := by
    have size := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin] at size
    omega
  obtain ⟨low,one⟩ := (h.away (mem_univ x)).rare83 n cut
  have upper (z) (i : z ∈ dual A univ x) :
      (label A univ x z).card * loss A z ≤
        (if z ∈ sevens A then 1 else 0) +
        2*(if (neighborsIn A (dual A univ x) z).card = 5 then 1 else 0) := by
    have eq := degree_split i
    have bound := endpoint _ (h.deg (mem_univ z))
      (neighborsIn A (dual A univ x) z).card (by omega) (low z i)
    rw [show (neighborsIn A univ z).card - (neighborsIn A (dual A univ x) z).card =
      (label A univ x z).card by omega] at bound
    simpa only [loss,mem_sevens] using bound
  have cap := sum_le_sum upper
  rw [sum_add_distrib,← mul_sum,← card_filter,← card_filter] at cap
  have sub : ((dual A univ x).filter (· ∈ sevens A)).card ≤ (sevens A).card :=
    card_le_card fun _ i => (mem_filter.mp i).2
  have lower (y) (i : y ∈ neighborsIn A univ x) :
      270 ≤ mass A univ + 2 * (neighborsIn A univ y).card +
        2 * ∑ z ∈ neighborsIn A (dual A univ x) y, loss A z := by
    have hit : x ∈ neighborsIn A univ y :=
      mem_neighbors.mpr ⟨mem_univ _,(mem_neighbors.mp i).2.symm⟩
    have same : @Finset.erase Point (fun a b => Classical.propDecidable (a = b))
        (neighborsIn A univ y) x = (neighborsIn A univ y).erase x := by
      ext
      simp only [mem_erase]
    rw [h.row (mem_univ x) i,same]
    have tail := sum_erase_add (neighborsIn A univ y) (loss A) hit
    rw [show loss A x = 2 by rw [loss,d]] at tail
    have := around h y
    have := deficit_line h y
    omega
  have need := sum_le_sum lower
  simp only [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,d,TripleWalks.by_middle] at need
  unfold label at cap
  have eq := h.mass_split (mem_univ x)
  unfold rowsum at eq
  omega

end Erdos151.MarkSums.WalkDeficit
