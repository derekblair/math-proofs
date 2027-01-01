import MathProofs.Erdos151.RamseyHighSixIsolated

/-! When six doubles fit the second partition, all doubles fitting the first fit both. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
theorem fit_both (p : Full A L) (k : K.card = 3) (j : J.card = 3)
    (cover : block L K ∪ block L J = triples L) (many : 6 ≤ (fit L J).card) :
    fit L K ⊆ fit L J := by
  obtain ⟨x,_,l,r⟩ := p.escape k j 0
  obtain ⟨y,ne,a,b⟩ := p.escape k j x
  have sub : {y,x} ⊆ twice L \ fit L J := by
    intro z m
    rcases mem_insert.mp m with e|e
    · subst z
      exact mem_sdiff.mpr ⟨(off_double p.toProfile k j cover a b).1,fun u => b (mem_filter.mp u).2⟩
    have h := mem_singleton.mp e
    subst z
    exact mem_sdiff.mpr ⟨(off_double p.toProfile k j cover l r).1,fun u => r (mem_filter.mp u).2⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_pair_eq_two_iff.mpr ne,card_sdiff_of_subset (filter_subset _ _),p.eight]
    omega)
  intro z m
  obtain ⟨i,s⟩ := mem_filter.mp m
  by_contra no
  have h := mem_sdiff.mpr ⟨i,no⟩
  rw [← eq] at h
  rcases mem_insert.mp h with e|e
  · exact a (by rw [← e]; exact s)
  exact l (by rw [← mem_singleton.mp e]; exact s)

theorem diagonal (p : Full A L) (k : K.card = 3) (j : J.card = 3)
    (size : (K ∩ J).card = 2) :
    ∃ z, ¬ OnSide (L z) K ∧ ¬ OnSide (L z) J ∧
      (∃ a ∈ K ∩ J, a ∈ L z) ∧ (∃ b ∈ other K ∩ other J, b ∈ L z) := by
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < (K ∩ J).card by omega)
  obtain ⟨u,v⟩ := mem_inter.mp m
  have marks := p.rows.marks _ (p.rows.row_ind a)
  rw [p.full_row a] at marks
  have := card_union_add_card_inter K J
  obtain ⟨b,n,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (K ∪ J).card < ((row L a).biUnion L).card by omega)
  obtain ⟨z,i,h⟩ := mem_biUnion.mp n
  have t : a ∈ L z := (mem_filter.mp i).2
  have f : b ∉ K := fun r => out (mem_union_left _ r)
  have g : b ∉ J := fun r => out (mem_union_right _ r)
  exact ⟨z,fun s => Or.elim s (fun l => f (l h)) (fun r => mem_other.mp (r t) u),
    fun s => Or.elim s (fun l => g (l h)) (fun r => mem_other.mp (r t) v),
    ⟨a,m,t⟩,⟨b,mem_inter.mpr ⟨mem_other.mpr f,mem_other.mpr g⟩,h⟩⟩

theorem diagonal_hit (k : K.card = 3) (size : (K ∩ J).card = 2)
    (hit : ∃ a ∈ K ∩ J, a ∈ L z)
    (d : (L x).card = 2) (inc : L x ⊆ K) (s : OnSide (L x) J) : ¬ Disjoint (L z) (L x) := by
  obtain ⟨a,m,u⟩ := hit
  have sub : L x ⊆ K ∩ J := by
    rcases s with l|r
    · exact fun _ i => mem_inter.mpr ⟨inc i,l i⟩
    have sub : L x ⊆ K ∩ other J := fun _ i => mem_inter.mpr ⟨inc i,r i⟩
    have := card_le_card sub
    have := cell_partition K J
    omega
  have eq := eq_of_subset_of_card_le sub (by rw [size,d])
  exact fun dis => disjoint_left.mp dis u (by rw [eq]; exact m)

end Full

end Erdos151.MarkSums.HighSix
