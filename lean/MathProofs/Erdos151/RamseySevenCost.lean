import MathProofs.Erdos151.RamseySilent

/-! A group of three with only five contacts to seven blanks
misses at least two. Deleting both gives a lower bound on the
internal mass, even when the two are adjacent. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

theorem Frozen.Rows.two_misses (h : Rows A L) (seven : (blank L).card = 7)
    (three : (group L a).card = 3) (few : links A (blank L) (group L a) ≤ 5) :
    14 ≤ mass A (blank L) := by
  let D := (blank L).filter fun x => (neighborsIn A (group L a) x).card < 1
  have each (x) (_ : x ∈ blank L) :
      1 ≤ (neighborsIn A (group L a) x).card +
        if (neighborsIn A (group L a) x).card < 1 then 1 else 0 := by split <;> omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one,seven,sum_add_distrib,← card_filter] at t
  change 7 ≤ links A (blank L) (group L a) + D.card at t
  obtain ⟨x,p,y,q,ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
  have dx := h.missing_degree three (mem_filter.mp p).1 (mem_filter.mp p).2
  have dy := h.missing_degree three (mem_filter.mp q).1 (mem_filter.mp q).2
  let B := blank L
  have mx : x ∈ B := (mem_filter.mp p).1
  have my : y ∈ B.erase x := mem_erase.mpr ⟨ne.symm,(mem_filter.mp q).1⟩
  have erase (U : Finset (Fin 34)) (v : Fin 34) (mv : v ∈ U) :
      mass A (U.erase v) + 2 * (neighborsIn A U v).card = mass A U := by
    have r := mass_erase A mv
    have same : @Finset.erase (Fin 34) (fun a b => Classical.propDecidable (a = b))
        U v = U.erase v := by ext; simp only [mem_erase]
    rwa [same] at r
  have ex := erase B x mx
  have ey := erase _ _ my
  have eq : neighborsIn A (B.erase x) y = (neighborsIn A B y).erase x := by
    ext u
    simp only [mem_neighbors,mem_erase,and_assoc]
  rw [eq] at ey
  have le := card_le_card (show neighborsIn A B y ⊆ insert x ((neighborsIn A B y).erase x) by
    intro u m
    by_cases same : u = x
    · exact mem_insert.mpr (.inl same)
    exact mem_insert_of_mem (mem_erase.mpr ⟨same,m⟩))
  have u := card_insert_le x ((neighborsIn A B y).erase x)
  have sub : (B.erase x).erase y ⊆ blank L := (erase_subset _ _).trans (erase_subset _ _)
  have low := (edge_bounds 3 (by decide) (h.blanks.restrict sub)).2
  rw [card_erase_of_mem my,card_erase_of_mem mx,show B.card = 7 from seven] at low
  change 4 ≤ mass A ((B.erase x).erase y) at low
  unfold B at *
  omega

theorem Frozen.Rows.seven_hits (h : Rows A L) (c : CoversBlanks A L)
    (seven : (blank L).card = 7) (p : (once L).card = 20) :
    (twice L).card ≤ 2 ∧ mass A univ ≤ 260 := by
  have hit (x) (m : x ∈ twice L) : ¬ Silent A L x := by
    intro no
    obtain ⟨i,j,ne,lab⟩ := card_eq_two.mp (mem_filter.mp m).2
    have t := h.silent_cost ne lab no
    have u := h.other_groups ne 5 10 (h.seven_line seven)
    rw [seven] at t u
    have := h.seven_reserve c seven i
    have := h.seven_reserve c seven j
    omega
  have cost := all_hits hit
  have bd := h.blank_space
  rw [seven] at bd
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [seven] at low
  change 12 ≤ mass A (blank L) at low
  have q : (twice L).card ≤ 2 := by
    by_cases big : 14 ≤ mass A (blank L)
    · have t := sum_le_sum (s := univ) fun i _ => h.seven_line seven i
      rw [← mul_sum,← Frozen.private_total,p,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
        Fintype.card_fin] at t
      omega
    have line (i) (_ : i ∈ (univ : Finset (Fin 6))) :
        4 * (group L i).card ≤ links A (blank L) (group L i) + 6 := by
      have := h.private_cap i
      have := h.seven_reserve c seven i
      by_cases g : (group L i).card = 4
      · have := h.full_contacts g
        omega
      have := h.two_misses seven (show (group L i).card = 3 by omega)
      omega
    have t := sum_le_sum line
    rw [← mul_sum,← Frozen.private_total,p,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
      Fintype.card_fin] at t
    omega
  have := h.budget
  have := double_count L
  exact ⟨q,by omega⟩

end Erdos151
