import MathProofs.Erdos151.RamseyMissedCenters
import MathProofs.Erdos151.RamseySevenCenters

/-! A missed triple with three or more doubles leaves two short
rows. Use the center intersection when it has size at least two
and one mark from each center pair otherwise. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x a b : Point}

namespace MissedCenters

private theorem two_short (h : Rows A L) {r s : Fin 6} (ne : r ≠ s)
    (l : (row L r).card ≤ 7) (u : (row L s).card ≤ 7) :
    (∑ z, (L z).card) ≤ 46 := by
  have each (i : Fin 6) (_ : i ∈ (univ : Finset (Fin 6))) :
      (row L i).card + (if i = r then 1 else 0) + (if i = s then 1 else 0) ≤ 8 := by
    have := h.thin.cap _ (subset_univ _) (h.row_ind i)
    by_cases e : i = r
    · subst i
      rw [if_pos rfl,if_neg ne]
      omega
    rw [if_neg e]
    split
    · subst i
      omega
    omega
  have bound := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),
    sum_ite_eq',if_pos (mem_univ _),sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin,sum_rows] at bound
  omega

private theorem away {K J : Label} (h : Rows A L) (k : K.card = 3) (j : J.card = 3)
    (cover : ∀ z ≠ x, OnSide (L z) K ∨ OnSide (L z) J)
    {r : Fin 6} (i : r ∈ K ∩ J) (out : r ∉ L x) (two : 2 ≤ (K ∩ J).card) :
    (row L r).card ≤ 7 := by
  have sub : row L r ⊆ (univ \ {x}).filter fun z => r ∈ L z := by
    intro z m
    have u : r ∈ L z := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun v =>
      out ((mem_singleton.mp v) ▸ u)⟩,u⟩
  have := card_le_card sub
  have := cell_row_on (S := univ \ {x}) h k j
    (fun z m => cover z (fun e => (mem_sdiff.mp m).2 (mem_singleton.mpr e))) r i
  omega

private theorem at_center (p : MissedCenters A L x a b) (high : 47 ≤ ∑ z, (L z).card)
    {r : Fin 6} (i : r ∈ L a) {z : Point} (u : r ∈ L z) (m : z ∈ triples L)
    (side : OnSide (L z) (L a)) : z = a := by
  have eq := (mem_block.mp (on_block (mem_triple.mp p.left.mem) m side)).resolve_right
    (fun e => mem_other.mp (show r ∈ other (L a) by rw [← e]; exact u) i)
  exact card_le_one_iff.mp (p.one high).le (mem_cls.mpr eq) (mem_cls.mpr rfl)

private theorem common (p : MissedCenters A L x a b) (high : 47 ≤ ∑ z, (L z).card)
    (two : 2 ≤ (L a ∩ L b).card) (r : Fin 6) (i : r ∈ L a ∩ L b) :
    (row L r).card ≤ 7 := by
  have h := p.seven.rows
  by_cases inside : r ∈ L x
  · have sub : row L r ⊆ insert x (insert a (insert b (group L r))) := by
      intro z m
      have u : r ∈ L z := (mem_filter.mp m).2
      rw [mem_insert,mem_insert,mem_insert]
      by_cases e : z = x
      · exact .inl e
      have pos := card_pos.mpr (show (L z).Nonempty from ⟨r,u⟩)
      by_cases one : (L z).card = 1
      · have eq := eq_of_subset_of_card_le (show ({r} : Label) ⊆ L z from
          singleton_subset_iff.mpr u) (by rw [card_singleton]; omega)
        exact .inr (.inr (.inr (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)))
      by_cases pair : (L z).card = 2
      · exact (mem_other.mp (near_triple h (p.seven.second p.triple p.miss pair).1 u) inside).elim
      have t : z ∈ triples L := mem_triple.mpr (by have := p.seven.small z; omega)
      rcases p.cover z e with l|v
      · exact .inr (.inl (p.at_center high (mem_inter.mp i).1 u t l))
      exact .inr (.inr (.inl (p.swap.at_center high (mem_inter.mp i).2 u t v)))
    have := card_le_card sub
    have := card_insert_le x (insert a (insert b (group L r)))
    have := card_insert_le a (insert b (group L r))
    have := card_insert_le b (group L r)
    have := h.private_cap r
    omega
  exact away h (mem_triple.mp p.left.mem) (mem_triple.mp p.right.mem) p.cover i inside two

private theorem separate (p : MissedCenters A L x a b) (high : 47 ≤ ∑ z, (L z).card)
    (few : (L a ∩ L b).card ≤ 1) :
    ∃ r ∈ L a, r ∉ L b ∧ (row L r).card ≤ 7 := by
  obtain ⟨d,n,sub,out⟩ := p.pair high
  obtain ⟨r,m,no⟩ := exists_mem_notMem_of_card_lt_card
    (show (L a ∩ L b).card < (L d).card by omega)
  have v : r ∉ L b := fun j => no (mem_inter.mpr ⟨sub m,j⟩)
  have k := mem_triple.mp p.left.mem
  have j := other_three (mem_triple.mp p.right.mem)
  have count := card_sdiff_add_card_eq_card (show L a ∩ L b ⊆ L a from inter_subset_left)
  have eq : L a \ (L a ∩ L b) = L a ∩ other (L b) := by
    ext i
    simp only [mem_sdiff,mem_inter,mem_other]
    tauto
  rw [eq] at count
  exact ⟨r,sub m,v,away (x := x) p.seven.rows k j
    (fun z ne => (p.cover z ne).imp_right OnSide.flip)
    (mem_inter.mpr ⟨sub m,mem_other.mpr v⟩) (mem_other.mp (out m)) (by omega)⟩

theorem impossible (p : MissedCenters A L x a b) (high : 47 ≤ ∑ z, (L z).card) : False := by
  by_cases two : 2 ≤ (L a ∩ L b).card
  · obtain ⟨r,i,s,j,ne⟩ := one_lt_card.mp (show 1 < (L a ∩ L b).card by omega)
    have := two_short p.seven.rows ne (p.common high two r i) (p.common high two s j)
    omega
  obtain ⟨r,i,_,l⟩ := p.separate high (by omega)
  obtain ⟨s,_,out,u⟩ := p.swap.separate high (by rw [inter_comm]; omega)
  have ne : r ≠ s := fun e => out (e ▸ i)
  have := two_short p.seven.rows ne l u
  omega

end MissedCenters

theorem Seven127.missed_limit (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (i : x ∈ triples L) (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    (∑ z, (L z).card) ≤ 46 := by
  by_contra! high
  have big : 2 ≤ (L x).card := by have := mem_triple.mp i; omega
  obtain ⟨a,b,c,d,diff,cover⟩ := p.centers many (by omega) big miss
  have data : MissedCenters A L x a b := ⟨p,many,i,miss,c,d,diff,cover⟩
  exact data.impossible high

end Erdos151.MarkSums.TripleBlocks
