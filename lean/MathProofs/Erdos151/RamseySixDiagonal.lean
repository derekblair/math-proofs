import MathProofs.Erdos151.RamseySixCells

/-! A full row on a large cell needs a double reaching the opposite cell.
At 47 incidences one such double cannot serve every full row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Tight

def Diag (L : Point → Label) (K J : Label) (z : Point) : Prop :=
  ¬ OnSide (L z) K ∧ ¬ OnSide (L z) J ∧
  (∃ a ∈ K ∩ J, a ∈ L z) ∧ (∃ b ∈ other K ∩ other J, b ∈ L z)

theorem Grid.find (g : Grid L K J) (p : Tight A L) {a : Fin 6} (m : a ∈ K ∩ J)
    (long : 8 ≤ (row L a).card) : ∃ z, Diag L K J z ∧ a ∈ L z := by
  obtain ⟨u,v⟩ := mem_inter.mp m
  have := p.rows.marks _ (p.rows.row_ind a)
  have := card_union_add_card_inter K J
  have := g.k
  have := g.j
  have := g.size
  obtain ⟨b,n,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (K ∪ J).card < ((row L a).biUnion L).card by omega)
  obtain ⟨z,i,h⟩ := mem_biUnion.mp n
  have t : a ∈ L z := (mem_filter.mp i).2
  have f : b ∉ K := fun r => out (mem_union_left _ r)
  have q : b ∉ J := fun r => out (mem_union_right _ r)
  exact ⟨z,⟨fun s => Or.elim s (fun l => f (l h)) (fun r => mem_other.mp (r t) u),
    fun s => Or.elim s (fun l => q (l h)) (fun r => mem_other.mp (r t) v),
    ⟨a,m,t⟩,⟨b,mem_inter.mpr ⟨mem_other.mpr f,mem_other.mpr q⟩,h⟩⟩,t⟩

theorem Grid.escape_pair (g : Grid L K J) (p : Tight A L) (B : Label)
    (many : 48 + B.card < (∑ z, (L z).card) + 4) :
    ∃ z, Diag L K J z ∧ ¬ L z ⊆ B := by
  let S := (K ∩ J) ∪ (other K ∩ other J)
  have dis : Disjoint (K ∩ J) (other K ∩ other J) := disjoint_left.mpr fun a i j =>
    mem_other.mp (mem_inter.mp j).1 (mem_inter.mp i).1
  have size : S.card = 4 := by unfold S; rw [card_union_of_disjoint dis,g.size,g.flip.size]
  by_contra no
  have short (a) (i : a ∈ S \ B) : (row L a).card ≤ 7 := by
    obtain ⟨u,out⟩ := mem_sdiff.mp i
    by_contra! big
    rcases mem_union.mp u with m|m
    · obtain ⟨z,d,t⟩ := g.find p m big
      exact no ⟨z,d,fun sub => out (sub t)⟩
    obtain ⟨z,⟨l,r,h,j⟩,t⟩ := g.flip.find p m big
    rw [other_other,other_other] at j
    exact no ⟨z,⟨fun s => l s.flip,fun s => r s.flip,j,h⟩,fun sub => out (sub t)⟩
  have := p.short_set _ short
  have := card_le_card (show S ⊆ (S \ B) ∪ B from by
    intro a i
    by_cases m : a ∈ B
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_sdiff.mpr ⟨i,m⟩))
  have := card_union_le (S \ B) B
  omega

def outerD (L : Point → Label) (K J : Label) := twice L \ (fit L K ∪ fit L J)

theorem Grid.out (g : Grid L K J) (p : Tight A L) (d : Diag L K J z) :
    z ∈ outerD L K J ∧ 4 ≤ (neighborsIn A (twice L) z).card ∧
    Disjoint (neighborsIn A (twice L) z) (fit L K ∩ fit L J) := by
  obtain ⟨i,zero⟩ := off_double p.toProfile g.k g.j g.cover d.1 d.2.1
  have no : z ∉ fit L K ∪ fit L J := fun m => (mem_union.mp m).elim
    (fun u => d.1 (mem_filter.mp u).2) (fun u => d.2.1 (mem_filter.mp u).2)
  have := p.need z
  rw [mem_two.mp i,zero] at this
  refine ⟨mem_sdiff.mpr ⟨i,no⟩,by omega,disjoint_left.mpr ?_⟩
  intro w n m
  obtain ⟨u,e⟩ := mem_neighbors.mp n
  obtain ⟨l,r⟩ := mem_inter.mp m
  have s := (mem_filter.mp r).2
  rcases (mem_filter.mp l).2 with h|h
  · exact diagonal_hit g.k g.size d.2.2.1 (mem_two.mp u) h s (p.rows.apart _ _ e)
  exact diagonal_hit g.flip.k g.flip.size d.2.2.2 (mem_two.mp u) h s.flip (p.rows.apart _ _ e)

end Tight

end Erdos151.MarkSums.HighSix
