import MathProofs.Erdos151.RamseyBlank39

/-! At 39 incidences all but at most one blank have eight
neighbors of degree eight. Their deletions leave 66 edges at
130 and 67 edges at 131. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

def fullCut (A : SimpleGraph Point) (x : Point) : Prop :=
  (neighborsIn A univ x).card = 8 ∧ mass A univ = mass A (dual A univ x) + 128

theorem blank_cuts (h : Rows A L) (t : (blank L).card = 3)
    (cost : gains A L + blankLoad A L ≤ 1) :
    2 ≤ ((blank L).filter (fullCut A)).card := by
  have paid := eight_at39 h (by omega)
  have each (x) (i : x ∈ blank L) :
      1 ≤ (if fullCut A x then 1 else 0) + ∑ y ∈ neighborsIn A univ x, extra (L y).card := by
    have eight := paid x (by have := (mem_filter.mp i).2; omega)
    by_cases ok : fullCut A x
    · rw [if_pos ok]; omega
    rw [if_neg ok,zero_add]
    by_contra! low
    have high (y) (j : y ∈ neighborsIn A univ x) : (neighborsIn A univ y).card = 8 := by
      have one := single_le_sum (f := fun z => extra (L z).card)
        (fun _ _ => Nat.zero_le _) j
      exact paid y (by unfold extra at one low; omega)
    have total := sum_congr rfl high
    rw [sum_const,smul_eq_mul,eight,← rowsum] at total
    have := h.thin.mass_split (mem_univ x)
    exact ok ⟨eight,by omega⟩
  have := sum_le_sum each
  rw [sum_const,smul_eq_mul,t,sum_add_distrib,← card_filter,TripleWalks.by_middle] at this
  unfold blankLoad at cost
  omega

theorem tight_triples (h : Rows A L) (cost : gains A L ≤ 1)
    (x : Point) (three : (L x).card = 3) : (neighborsIn A univ x).card = 5 := by
  have upper := single_le_sum (s := univ)
    (f := fun z => gain (L z).card (neighborsIn A univ z).card)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  have bound := upper.trans cost
  have := min_five h.thin x
  have := h.degree x
  by_contra ne
  rw [three,show (neighborsIn A univ x).card = 6 by omega,show gain 3 6 = 2 by decide] at bound
  omega

end Erdos151.MarkSums
