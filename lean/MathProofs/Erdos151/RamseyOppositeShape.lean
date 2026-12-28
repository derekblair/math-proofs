import MathProofs.Erdos151.RamseyOppositeSquare

/-! Three edges and two blocks are necessary. Every double must
meet the five triples, hence fit at least one of the two partitions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}

theorem proper (p : Five A L) (k : K.card = 3) : (block L K).card ≤ 4 := by
  have := p.size
  by_contra! big
  exact p.no_five_block k (eq_of_subset_of_card_le (block_sub k) (by omega))

theorem parts (p : Five A L) :
    ∃ K J, K.card = 3 ∧ J.card = 3 ∧ Disjoint (block L K) (block L J) ∧
      block L K ∪ block L J = triples L := by
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (triples L).card by rw [p.size]; decide)
  have k := mem_triple.mp i
  obtain ⟨b,j,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (block L (L a)).card < (triples L).card by have := p.proper k; rw [p.size]; omega)
  exact ⟨L a,L b,k,mem_triple.mp j,block_disjoint out,p.two i j out⟩

theorem forest (p : Five A L) (k : K.card = 3) :
    mass A (block L K) ≤ 2*((block L K).card - 1) := by
  have := p.proper k
  have cap := LowPairs.mass_bound p.rows.thin.tf (block L K)
  by_contra! big
  have four : (block L K).card = 4 := by
    by_contra ne
    have lim : (block L K).card ≤ 3 := by omega
    rcases (show (block L K).card = 0 ∨ (block L K).card = 1 ∨
        (block L K).card = 2 ∨ (block L K).card = 3 by omega) with e|e|e|e <;>
      rw [e] at cap big <;> norm_num at cap big <;> omega
  rw [four] at cap big
  obtain ⟨_,even⟩ := mass_even A (block L K)
  exact p.no_square k four (by omega)

theorem three_edges (p : Five A L) : mass A (triples L) = 6 := by
  obtain ⟨U,V,u,v,sep,cover⟩ := p.parts
  have split := block_split p.rows u (triples L) (Subset.refl _) (block_sub u)
  have rest : triples L \ block L U = block L V := by
    rw [← cover]
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun i => i.1.resolve_left i.2,fun j => ⟨.inr j,fun i => disjoint_left.mp sep i j⟩⟩
  rw [rest] at split
  have size := card_union_of_disjoint sep
  rw [cover,p.size] at size
  have := p.proper u
  have := p.proper v
  have := p.forest u
  have := p.forest v
  have := p.six
  omega

theorem hit (p : Five A L) (x) (d : (L x).card = 2) :
    (neighborsIn A (triples L) x).Nonempty := by
  by_contra no
  have := p.four_edges (show Miss A L x from ⟨d,card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp no)⟩)
  have := p.three_edges
  omega

theorem cover (p : Five A L)
    (all : block L K ∪ block L J = triples L) : SideCover L K J := by
  intro x
  have fit (y) (i : y ∈ triples L) := mem_union.mp (all.symm.subset i)
  by_cases small : (L x).card ≤ 1
  · exact .inl (side_small K small)
  by_cases two : (L x).card = 2
  · obtain ⟨y,m⟩ := p.hit x two
    obtain ⟨t,e⟩ := mem_neighbors.mp m
    exact (fit y t).imp (side_opposite p.rows e) (side_opposite p.rows e)
  have := p.rows.degree x
  have := p.floor x
  exact (fit x (mem_triple.mpr (by omega))).imp side_of_block side_of_block

end Erdos151.MarkSums.WalkDeficit.Five
