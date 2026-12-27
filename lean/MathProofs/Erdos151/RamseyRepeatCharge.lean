import MathProofs.Erdos151.RamseyBlankBalance
import MathProofs.Erdos151.RamseyTallContacts
import MathProofs.Erdos151.RamseyTripleWalks
import MathProofs.Erdos151.RamseySharedPair

/-! Keep the weight at the nonblank end of a blank contact. At six
blanks and nineteen singletons, repeating a double costs four units. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

def blankLoad (A : SimpleGraph Point) (L : Point → Label) :=
  ∑ y, (neighborsIn A (blank L) y).card * extra (L y).card

theorem blank_load_sum (A : SimpleGraph Point) (L : Point → Label) :
    blankLoad A L + links A (blank L) univ =
      (∑ x ∈ blank L, ∑ y ∈ neighborsIn A univ x, (L y).card) + mass A (blank L) := by
  have each (x : Point) (_ : x ∈ blank L) :
      (∑ y ∈ neighborsIn A univ x, extra (L y).card) + (neighborsIn A univ x).card =
        (∑ y ∈ neighborsIn A univ x, (L y).card) + (neighborsIn A (blank L) x).card := by
    have cut : (neighborsIn A univ x).filter (fun y => (L y).card = 0) =
        neighborsIn A (blank L) x := by
      ext y
      simp only [mem_neighbors,mem_filter,blank,mem_univ,true_and,and_comm]
    have point (y) (_ : y ∈ neighborsIn A univ x) :
        extra (L y).card + 1 = (L y).card + if (L y).card = 0 then 1 else 0 := by
      unfold extra
      split <;> omega
    have := sum_congr rfl point
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter,cut] at this
    exact this
  have := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,TripleWalks.by_middle] at this
  exact this

theorem loaded_ledger (h : Rows A L) :
    edgeTotal A L + 2 * fees A L + (∑ a, links A (blank L) (row L a)) + blankLoad A L ≤
      14 * mass A univ + weighted A (fun x => extra (L x).card) + 8 * (blank L).card := by
  rw [row_contacts]
  have deg := sum_le_sum (s := blank L) fun x _ => h.thin.deg (mem_univ x)
  rw [sum_const,smul_eq_mul] at deg
  change links A (blank L) univ ≤ _ at deg
  have := exact_ledger h
  have := blank_load_sum A L
  omega

theorem repeat_cost (h : Rows A L) (c : CoversBlanks A L)
    (t : (blank L).card = 6)
    {x y : Point} (ne : x ≠ y) (two : (L x).card = 2) (same : L x = L y) :
    (once L).card + 22 + ((once L).card - 18) ≤
      (∑ a, links A (blank L) (row L a)) + blankLoad A L := by
  obtain ⟨a,b,d,eq⟩ := card_eq_two.mp two
  have pair := h.repeated_pair d ne eq (same.symm.trans eq)
  have load : (neighborsIn A (blank L) x).card + (neighborsIn A (blank L) y).card ≤
      blankLoad A L := by
    have le := sum_le_sum_of_subset
      (f := fun z => (neighborsIn A (blank L) z).card * extra (L z).card)
      (subset_univ ({x,y} : Finset Point))
    rw [sum_pair ne,← same,two,show extra 2 = 1 by rfl,mul_one,mul_one] at le
    exact le
  have each (i : Fin 6) : 2 * (group L i).card ≤ links A (blank L) (row L i) := by
    have := group_contact_line h c (by omega) i
    rw [t] at this
    omega
  have allRows := sum_le_sum (s := univ) fun i _ => each i
  rw [← mul_sum,← Frozen.private_total] at allRows
  have bm : b ∈ univ.erase a := mem_erase.mpr ⟨d.symm,mem_univ _⟩
  have rest := sum_le_sum (s := (univ.erase a).erase b) fun i _ => each i
  rw [← mul_sum] at rest
  have p := Frozen.private_total L
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm] at p
  have six (i : Fin 6) : 6 ≤ links A (blank L) (row L i) := by
    have := row_contact_floor h c i
    split at this <;> omega
  have floor := sum_le_sum (s := univ) fun i _ => six i
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at floor
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm] at floor allRows ⊢
  have := six a
  have := six b
  omega

theorem repeat_charge (h : Rows A L) (c : CoversBlanks A L)
    (t : (blank L).card = 6) (p : (once L).card = 19)
    {x y : Point} (ne : x ≠ y) (two : (L x).card = 2) (same : L x = L y) :
    42 ≤ (∑ a, links A (blank L) (row L a)) + blankLoad A L := by
  have := repeat_cost h c t ne two same
  omega

end Erdos151.MarkSums
