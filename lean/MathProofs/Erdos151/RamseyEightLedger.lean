import MathProofs.Erdos151.RamseyEightPlaces
import MathProofs.Erdos151.RamseyEightLow

/-! Count private contacts twice on all eight blanks and once
more on the four blanks of internal degree two. The lower bound
per group and the available degrees give the same total. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Finset Point} {x : Point}

theorem group_sum (A : SimpleGraph Point) (L : Point → Label) (D : Finset Point) :
    (∑ a, links A D (group L a)) = links A D (once L) := by
  simp_rw [links_flip A D]
  exact (links_groups (group_partition L)).symm

theorem private_sum (A : SimpleGraph Point) (L : Point → Label) (x : Point) :
    (∑ a, (neighborsIn A (group L a) x).card) = (neighborsIn A (once L) x).card := by
  simpa only [links,sum_singleton] using group_sum A L {x}

theorem LowSet.missed_group (u : LowSet A L X) (m : x ∈ blank L) :
    ∃ a, (neighborsIn A (group L a) x).card = 0 := by
  by_contra! all
  have each (a : Fin 6) (_ : a ∈ univ) : 1 ≤ (neighborsIn A (group L a) x).card :=
    Nat.one_le_iff_ne_zero.mpr (all a)
  have cost := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,private_sum] at cost
  have dis : Disjoint (blank L) (once L) := (disjoint_union_left.mp (Frozen.parts L).2).1
  have room := links_mono (G := A) (U := {x}) (subset_univ (blank L ∪ once L))
  rw [links_flip,links_split dis,links_flip A univ] at room
  simp only [links,sum_singleton] at room
  have := u.rows.thin.deg (mem_univ x)
  have i : x ∈ X := by
    by_contra out
    have := u.high x (mem_sdiff.mpr ⟨m,out⟩)
    omega
  have := u.low x i
  rcases u.places.2 with ⟨a,g⟩|⟨b,none⟩
  · have more := low_hits u.rows u.eight a m (u.low x i)
    have strict := sum_lt_sum each ⟨a,mem_univ _,by omega⟩
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,private_sum] at strict
    omega
  have le := single_le_sum (f := fun y => (neighborsIn A (group L b) y).card)
    (fun _ _ => Nat.zero_le _) i
  unfold links at none
  have := all b
  omega

theorem LowSet.available (u : LowSet A L X) (m : x ∈ blank L) :
    (neighborsIn A (blank L) x).card + (neighborsIn A (once L) x).card ≤ 7 := by
  obtain ⟨a,none⟩ := u.missed_group m
  have hit := card_pos.mpr (u.cover a x m)
  have space := u.rows.row_budget_on a {x}
  simp only [links,sum_singleton,card_singleton] at space
  have eq := private_sum A L x
  rw [← add_sum_erase _ _ (mem_univ a)] at eq
  omega

theorem LowSet.line (u : LowSet A L X) (a : Fin 6) :
    11 * (group L a).card ≤ 2 * links A (blank L) (group L a) + links A X (group L a) + 14 ∧
    (11 * (group L a).card = 2 * links A (blank L) (group L a) + links A X (group L a) + 14 →
      2 ≤ (group L a).card ∧ (group L a).card ≤ 3) := by
  have four := u.places.1
  have := u.rows.private_cap a
  by_cases full : (group L a).card = 4
  · have low := sum_le_sum (s := X) fun y i => low_hits u.rows u.eight a (u.sub i) (u.low y i)
    rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at low
    change _ ≤ links A X (group L a) + _ at low
    have := u.rows.full_contacts full
    have := u.eight
    omega
  by_cases three : (group L a).card = 3
  · have := u.three_cost three
    have := u.rows.eight_line u.eight a
    omega
  by_cases two : (group L a).card = 2
  · have := few_small u.rows u.eight u.sub four u.low two
    omega
  omega

theorem LowSet.limits (u : LowSet A L X) :
    links A (blank L) (once L) ≤ 36 ∧ links A X (once L) ≤ 20 := by
  have first := sum_le_sum (s := blank L) fun _ i => u.available i
  have second := sum_le_sum (s := X) fun _ i => u.available (u.sub i)
  rw [sum_add_distrib,sum_const,smul_eq_mul,u.eight] at first
  rw [sum_add_distrib,sum_congr rfl u.low,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    u.places.1] at second
  change mass A (blank L) + links A (blank L) (once L) ≤ _ at first
  change _ + links A X (once L) ≤ _ at second
  have := u.count
  have := u.places.1
  omega

theorem LowSet.totals (u : LowSet A L X) :
    links A (blank L) (once L) = 36 ∧ links A X (once L) = 20 := by
  have total := sum_le_sum (s := univ) fun i _ => (u.line i).1
  rw [← mul_sum,← Frozen.private_total,u.sixteen,sum_add_distrib,sum_add_distrib,
    ← mul_sum,group_sum,group_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have := u.limits
  omega

theorem LowSet.payment (u : LowSet A L X) (a : Fin 6) :
    ((group L a).card = 2 ∧ links A X (group L a) = 0 ∧ links A (blank L) (group L a) = 4) ∨
    ((group L a).card = 3 ∧ links A X (group L a) = 5 ∧ links A (blank L) (group L a) = 7) := by
  have eq (i : Fin 6) :
      11 * (group L i).card = 2 * links A (blank L) (group L i) + links A X (group L i) + 14 := by
    by_contra ne
    have strict := sum_lt_sum (s := univ) (fun j _ => (u.line j).1)
      ⟨i,mem_univ _,lt_of_le_of_ne (u.line i).1 ne⟩
    rw [← mul_sum,← Frozen.private_total,u.sixteen,sum_add_distrib,sum_add_distrib,
      ← mul_sum,group_sum,group_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at strict
    have := u.totals
    omega
  have low (i : Fin 6) (_ : i ∈ univ) :
      5 * (group L i).card ≤ links A X (group L i) + 10 := by
    have := (u.line i).2 (eq i)
    by_cases three : (group L i).card = 3
    · have := u.three_cost three
      have := u.places.1
      omega
    omega
  have paid : 5 * (group L a).card = links A X (group L a) + 10 := by
    by_contra ne
    have strict := sum_lt_sum low ⟨a,mem_univ _,lt_of_le_of_ne (low a (mem_univ _)) ne⟩
    rw [← mul_sum,← Frozen.private_total,u.sixteen,sum_add_distrib,group_sum,sum_const,
      smul_eq_mul,card_univ,Fintype.card_fin,u.totals.2] at strict
    omega
  have := eq a
  have := (u.line a).2 (eq a)
  omega

end Erdos151.MarkSums.EightBlanks
