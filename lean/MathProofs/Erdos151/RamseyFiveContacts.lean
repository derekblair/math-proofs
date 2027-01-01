import MathProofs.Erdos151.RamseyBlankCharge

/-! A row meets each blank at least once. At five blanks each full
private group requires one more contact. Count by marks, so a contact
with a larger label contributes once for each mark on it. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem row_contacts (A : SimpleGraph Point) (L : Point → Label) (D : Finset Point) :
    (∑ a, links A D (row L a)) = ∑ x ∈ D, ∑ y ∈ neighborsIn A univ x, (L y).card := by
  unfold links
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have eq (a) : neighborsIn A (row L a) x =
      (neighborsIn A univ x).filter fun y => a ∈ L y := by
    ext y
    simp only [mem_neighbors,row,mem_filter,mem_univ,true_and,and_comm]
  simp only [eq,card_filter]
  rw [sum_comm]
  simp only [← card_filter,filter_mem_eq_inter,univ_inter]

/-- A full private group forces extra contacts once there are more
than four blanks. For the other rows use coverage. -/
theorem row_contact_floor (h : Rows A L) (c : CoversBlanks A L) (a : Fin 6) :
    (if (group L a).card = 4 then 2 * (blank L).card - 4 else (blank L).card) ≤
      links A (blank L) (row L a) := by
  by_cases full : (group L a).card = 4
  · have sub : group L a ⊆ row L a := by
      intro y m
      exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp m).2]; simp⟩
    have bound := links_mono (G := A) (U := blank L) sub
    rw [links_flip,links_flip A (row L a)] at bound
    rw [if_pos full]
    have := h.full_contacts full
    omega
  have low := sum_le_sum (s := blank L) fun x m =>
    (show 1 ≤ (neighborsIn A (row L a) x).card from card_pos.mpr (c a x m))
  rw [sum_const,smul_eq_mul,mul_one] at low
  rw [if_neg full]
  exact low

theorem five_contacts (h : Rows A L) (c : CoversBlanks A L) (t : (blank L).card = 5) :
    (once L).card + 12 ≤ ∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card := by
  have each (a : Fin 6) (_ : a ∈ univ) :
      (group L a).card + 2 ≤ links A (blank L) (row L a) := by
    have := h.private_cap a
    have floor := row_contact_floor h c a
    split at floor <;> omega
  have total := sum_le_sum each
  rw [sum_add_distrib,← Frozen.private_total,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin,row_contacts] at total
  exact total

theorem five_charge (h : Rows A L) (c : CoversBlanks A L) (t : (blank L).card = 5) :
    edgeTotal A L + 2 * fees A L + (once L).card ≤
      14 * mass A univ + weighted A (fun x => extra (L x).card) + 28 := by
  have := five_contacts h c t
  have ledger := contact_ledger h
  rw [t] at ledger
  omega

end Erdos151.MarkSums
