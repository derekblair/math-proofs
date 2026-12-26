import MathProofs.Erdos151.RamseyHits

/-! Count contacts a second time on the blanks of internal degree two.
This bounds the number of singletons independently of the incidence sum. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)} {a : Fin 6}

private theorem two_misses (h : Rows A L) (eight : (blank L).card = 8)
    (three : (group L a).card = 3) (seven : links A (blank L) (group L a) = 7) :
    ∃ y ∈ blank L, ∃ z ∈ blank L, y ≠ z ∧
      (neighborsIn A (group L a) y).card < 1 ∧
      (neighborsIn A (group L a) z).card < 1 := by
  have miss : ∃ y ∈ blank L, (neighborsIn A (group L a) y).card < 1 := by
    by_contra! all
    have u := sum_le_sum all
    rw [sum_const,smul_eq_mul,mul_one] at u
    unfold links at seven
    omega
  obtain ⟨y,m,few⟩ := miss
  let B := dual A (blank L) y
  let N := neighborsIn A (blank L) y
  have size : B.card + N.card + 1 = (blank L).card := dual_size m
  have deg : N.card = 3 := by
    have := h.missing_degree three m few
    have := h.blanks.deg m
    unfold N
    omega
  have sub : B ⊆ blank L := sdiff_subset
  obtain ⟨small,ind⟩ := h.private_part a
  have inc : B ∪ group L a ⊆ dual A (blank L ∪ group L a) y := by
    intro x u
    rcases mem_union.mp u with b|p
    · obtain ⟨v,d,n⟩ := mem_dual.mp b
      exact mem_dual.mpr ⟨mem_union_left _ v,d,n⟩
    refine mem_dual.mpr ⟨mem_union_right _ p,?_,?_⟩
    · rintro rfl
      exact disjoint_left.mp (blank_disjoint L a) m p
    · exact fun e => (not_le.mpr few) (card_pos.mpr ⟨x,mem_neighbors.mpr ⟨p,e⟩⟩)
  have low : 2 * B.card ≤ links A B (group L a) + 3 :=
    ((small.away (mem_union_left _ m)).restrict inc).into_maximum three ind
      ((blank_disjoint L a).mono_left sub)
  have dis : Disjoint B N := disjoint_left.mpr fun _ b n =>
    (mem_dual.mp b).2.2 (mem_neighbors.mp n).2
  have total := links_mono (G := A) (U := group L a)
    (union_subset sub (show N ⊆ blank L from filter_subset _ _))
  rw [links_add dis,seven] at total
  have nextMiss : ∃ z ∈ N, (neighborsIn A (group L a) z).card < 1 := by
    by_contra! all
    have u := sum_le_sum all
    rw [sum_const,smul_eq_mul,mul_one] at u
    change N.card ≤ links A N (group L a) at u
    omega
  obtain ⟨z,n,v⟩ := nextMiss
  exact ⟨y,m,z,(mem_neighbors.mp n).1,(mem_neighbors.mp n).2.ne,few,v⟩

private theorem counted_twice (h : Rows A L) (eight : (blank L).card = 8)
    {X : Finset (Fin 34)} (sub : X ⊆ blank L) (four : X.card = 4)
    (two : ∀ x ∈ X, (neighborsIn A (blank L) x).card = 2)
    (three : ∀ x ∈ blank L \ X, (neighborsIn A (blank L) x).card = 3) (i : Fin 6) :
    17 * (group L i).card ≤ 2 * (links A (blank L) (group L i) + links A X (group L i)) + 28 := by
  let Y := blank L \ X
  have card : Y.card + X.card = (blank L).card := card_sdiff_add_card_eq_card sub
  have eq := links_add (G := A) (U := group L i) (show Disjoint Y X from sdiff_disjoint)
  rw [show Y ∪ X = blank L from sdiff_union_of_subset sub] at eq
  have one (x) (m : x ∈ Y) : (neighborsIn A (group L i) x).card ≤ 1 := by
    have deg := (h.private_part i).1.deg (mem_union_left _ (mem_sdiff.mp m).1)
    have split := links_split (G := A) (U := {x}) (blank_disjoint L i)
    simp only [links,sum_singleton] at split
    have := three x m
    omega
  have cap := sum_le_sum one
  rw [sum_const,smul_eq_mul,mul_one] at cap
  change links A Y (group L i) ≤ Y.card at cap
  have line := h.eight_line eight i
  have := h.private_cap i
  by_cases full : (group L i).card = 4
  · have := h.full_contacts full
    omega
  by_cases g : (group L i).card = 3
  · by_cases seven : links A (blank L) (group L i) = 7
    · obtain ⟨y,m,z,n,d,p,q⟩ := two_misses h eight g seven
      have inside (x) (u : x ∈ blank L) (v : (neighborsIn A (group L i) x).card < 1) : x ∈ Y := by
        refine mem_sdiff.mpr ⟨u,fun w => ?_⟩
        have := h.missing_degree g u v
        have := two x w
        omega
      have each (x) (u : x ∈ Y) : (neighborsIn A (group L i) x).card +
          (if x = y then 1 else 0) + (if x = z then 1 else 0) ≤ 1 := by
        have := one x u
        by_cases r : x = y
        · subst x
          rw [if_pos rfl,if_neg d]
          omega
        by_cases s : x = z
        · subst x
          rw [if_neg d.symm,if_pos rfl]
          omega
        rw [if_neg r,if_neg s]
        omega
      have loss := sum_le_sum each
      rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos (inside y m p),
        sum_ite_eq',if_pos (inside z n q),sum_const,smul_eq_mul,mul_one] at loss
      change links A Y (group L i) + 1 + 1 ≤ Y.card at loss
      omega
    omega
  omega

theorem Frozen.Rows.eight_private (h : Rows A L) (c : CoversBlanks A L)
    (eight : (blank L).card = 8) : (once L).card ≤ 16 := by
  by_contra! many
  obtain ⟨a,_,least⟩ := exists_min_image (univ : Finset (Fin 6))
    (fun i => (group L i).card) univ_nonempty
  have part := Frozen.private_total L
  rw [← add_sum_erase _ _ (mem_univ a)] at part
  have rest : 15 ≤ ∑ i ∈ univ.erase a, (group L i).card := by
    have t := sum_le_sum least
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← Frozen.private_total] at t
    omega
  have mass20 : mass A (blank L) = 20 := by
    have high := h.affine_budget c a 4 5 (fun i _ => h.eight_line eight i)
    have low := (edge_bounds 3 (by decide) h.blanks).2
    rw [eight] at low
    change 20 ≤ mass A (blank L) at low
    obtain ⟨_,even⟩ := mass_even A (blank L)
    omega
  let X := (blank L).filter fun x => (neighborsIn A (blank L) x).card = 2
  let Y := blank L \ X
  have sub : X ⊆ blank L := filter_subset _ _
  have two (x) (u : x ∈ X) : (neighborsIn A (blank L) x).card = 2 := (mem_filter.mp u).2
  have three (x) (u : x ∈ Y) : (neighborsIn A (blank L) x).card = 3 := by
    obtain ⟨m,out⟩ := mem_sdiff.mp u
    have small := (edge_bounds 2 (by decide) (h.blanks.away m)).1
    have size := dual_size (G := A) m
    have cut : cutoff 2 = 6 := by decide
    have := h.blanks.deg m
    have ne : (neighborsIn A (blank L) x).card ≠ 2 := fun e => out (mem_filter.mpr ⟨m,e⟩)
    omega
  have lx : links A X (blank L) = X.card * 2 := by
    rw [links,sum_congr rfl two,sum_const,smul_eq_mul]
  have four : X.card = 4 := by
    have ly : links A Y (blank L) = Y.card * 3 := by
      rw [links,sum_congr rfl three,sum_const,smul_eq_mul]
    have eq := links_add (G := A) (U := blank L) (show Disjoint Y X from sdiff_disjoint)
    rw [show Y ∪ X = blank L from sdiff_union_of_subset sub,links_self,mass20,lx,ly] at eq
    have : Y.card + X.card = (blank L).card := card_sdiff_add_card_eq_card sub
    omega
  have cost := sum_le_sum (s := univ.erase a) fun i _ => counted_twice h eight sub four two three i
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at cost
  have full := h.reserved c a
  have low := h.row_budget_on a X
  have cover := sum_le_sum (s := X) fun x u =>
    show 1 ≤ (neighborsIn A (row L a) x).card from card_pos.mpr (c a x (sub u))
  rw [sum_const,smul_eq_mul,mul_one] at cover
  change X.card ≤ links A X (row L a) at cover
  omega

end Erdos151
