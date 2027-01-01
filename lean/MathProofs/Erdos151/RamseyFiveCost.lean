import MathProofs.Erdos151.RamseyHits

/-! For five empty labels and 23 private vertices, charge doubles
avoiding the unique smaller group to the remaining degree budget. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)} {w : Fin 6}

theorem Frozen.Rows.short_group (h : Rows A L) (n : (once L).card = 23) :
    ∃ w, oneSmall L w := by
  obtain ⟨a,u⟩ := small_group (show (once L).card < 24 by omega)
  have key (b) (ne : b ≠ a) : (group L a).card = 3 ∧ (group L b).card = 4 := by
    have m : b ∈ univ.erase a := mem_erase.mpr ⟨ne,mem_univ _⟩
    have t := sum_le_sum (s := (univ.erase a).erase b) fun i _ => h.private_cap i
    rw [sum_const,smul_eq_mul,card_erase_of_mem m,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin] at t
    rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ m] at n
    have := h.private_cap b
    omega
  obtain ⟨b,d⟩ := exists_ne a
  exact ⟨a,(key b d).1,fun i ne => (key i ne).2⟩

theorem Frozen.Rows.five_cost (h : Rows A L) (c : CoversBlanks A L)
    (five : (blank L).card = 5) (f : oneSmall L w) : (offRow L w).card ≤ 1 := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [five] at low
  change 4 ≤ mass A (blank L) at low
  have budget := h.reserved_off c w
  have per (a) (u : a ∈ univ.erase w) : 6 ≤ links A (blank L) (group L a) := by
    have := h.full_contacts (f.2 a (mem_erase.mp u).1)
    omega
  have hit (z) (m : z ∈ offRow L w) : 1 ≤ (neighborsIn A (blank L) z).card := by
    by_contra! empty
    obtain ⟨two,no⟩ := mem_filter.mp m
    obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp two).2
    rw [lab,mem_insert,mem_singleton,not_or] at no
    have r := h.lower ne lab (Subset.refl _) (fun x v e =>
      (not_le.mpr empty) (card_pos.mpr ⟨x,mem_neighbors.mpr ⟨v,e⟩⟩))
    have ab := groups_disjoint (L := L) ne
    have d := disjoint_union_right.mpr ⟨blank_disjoint L a,blank_disjoint L b⟩
    have each (x) (v : x ∈ blank L) :
        4 ≤ (neighborsIn A (blank L ∪ (group L a ∪ group L b)) x).card := by
      have p := mem_union_left (group L a ∪ group L b) v
      have := (r.away p).excludes (ramsey_four _)
      have sz := dual_size (G := A) p
      rw [card_union_of_disjoint d,card_union_of_disjoint ab,
        f.2 a (Ne.symm no.1),f.2 b (Ne.symm no.2),five] at sz
      omega
    have t := sum_le_sum each
    change (∑ _x ∈ blank L, 4) ≤ links A (blank L) _ at t
    rw [sum_const,smul_eq_mul,five,links_split d,links_self,links_split ab] at t
    have am : a ∈ univ.erase w := mem_erase.mpr ⟨(Ne.symm no.1),mem_univ _⟩
    have bm : b ∈ (univ.erase w).erase a :=
      mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨(Ne.symm no.2),mem_univ _⟩⟩
    have rest := sum_le_sum (s := ((univ.erase w).erase a).erase b)
      fun i u => per i (mem_erase.mp (mem_erase.mp u).2).2
    rw [sum_const,smul_eq_mul,card_erase_of_mem bm,card_erase_of_mem am,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at rest
    rw [← add_sum_erase _ _ am,← add_sum_erase _ _ bm] at budget
    omega
  have t := sum_le_sum hit
  rw [sum_const,smul_eq_mul,mul_one] at t
  change (offRow L w).card ≤ links A (offRow L w) (blank L) at t
  have tot := sum_le_sum per
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at tot
  omega

theorem Frozen.Rows.five_short (h : Rows A L) (c : CoversBlanks A L)
    (long : ∀ a, 6 ≤ (row L a).card) (five : (blank L).card = 5)
    (p : (once L).card = 23) : 37 ≤ ∑ x, (L x).card := by
  obtain ⟨a,f⟩ := h.short_group p
  have cost := h.five_cost c five f
  have tot := sum_le_sum (s := univ.erase a) fun i _ => long i
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at tot
  have sum := sum_rows L
  rw [← add_sum_erase _ _ (mem_univ a)] at sum
  have per (x) (_ : x ∈ (univ : Finset (Fin 34))) :
      (if x ∈ twice L then 1 else 0) + (if x ∈ group L a then 1 else 0) ≤
        (if x ∈ offRow L a then 1 else 0) + if x ∈ row L a then 1 else 0 := by
    by_cases g : x ∈ group L a
    · have v : x ∈ row L a := mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp g).2]; simp⟩
      have out : x ∉ twice L := by simp [twice,(mem_filter.mp g).2]
      simp [v,out,g]
    simp only [offRow,row,mem_filter,mem_univ,true_and,ite_eq_right g]
    split_ifs <;> grind
  have t := sum_le_sum per
  simp only [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter] at t
  have := double_count L
  have := f.1
  omega

end Erdos151
